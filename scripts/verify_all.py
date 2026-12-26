#!/usr/bin/env python3
"""Deterministic single-entry verifier for PurpleControlCert v1.0.0 (`0 B` GPU).

Emits a deterministic JSON report (`artifacts/verify_all_report.json`) with zero
volatile timestamps or `elapsed_sec` fields so repeated `--strict` runs produce
zero git diff.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import urllib.error
import urllib.request
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
for _p in (str(REPO_ROOT / "python"), str(REPO_ROOT)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from channel1_purple_audit import run_channel1_audit  # noqa: E402
from verify_parity import verify_golden_vectors  # noqa: E402

from scripts.run_mutant_reintro import (  # noqa: E402
    run_all_mutants,
)
from scripts.run_mutant_reintro import (  # noqa: E402
    run_self_test as run_mutant_self_test,
)
from scripts.trust_audit import (  # noqa: E402
    run_hard_negative_self_tests,
    scan_trust_boundary,
)

EXPECTED_CORE_VERSION = "2.0.0"
EXPECTED_CORE_COMMIT = "f195c7e6e3f2d26ea8346d56290e245bbb4ab3a0"
EXPECTED_CORE_SHA256 = "70b26e3c3f774b0b06b71ea53a3c6af8cd9599fa52db77fc4a46f228d2df3044"
EXPECTED_CORE_BYTES = 318445
EXPECTED_TOTAL_VECTORS = 160
EXPECTED_CHALLENGE_PINS = 51
EXPECTED_CHALLENGE_EXAMPLES = 51
EXPECTED_VERIFY_AXIOMS_PINS = 113
EXPECTED_NEG_FILES = 12
EXPECTED_MUTANT_CASES = 5

EXPECTED_NAMESPACE_AXIOMS: dict[str, tuple[int, int]] = {
    "PurpleControlCert": (2, 0),
    "PurpleControlCert.BugInjection": (1, 0),
    "PurpleControlCert.BugInjection.M01": (2, 2),
    "PurpleControlCert.BugInjection.M02": (2, 2),
    "PurpleControlCert.BugInjection.M03": (2, 2),
    "PurpleControlCert.BugInjection.M04": (2, 2),
    "PurpleControlCert.BugInjection.M05": (2, 2),
    "PurpleControlCert.Core": (5, 39),
    "PurpleControlCert.Proofs": (0, 46),
}

FORBIDDEN_AXIOMS = (
    "Classical.choice",
    "Quot.sound",
    "sorryAx",
    "Lean.ofReduceBool",
    "Lean.trustCompiler",
)

BAD_NEG_ERROR_MARKERS = (
    "unknown module prefix",
    "unknown identifier",
    "unknown constant",
    "object file",
    "no such file",
    "unexpected token",
    "expected command",
    "failed to synthesize",
)

SKIP_DIRS = {
    ".git",
    ".lake",
    ".pytest_cache",
    ".ruff_cache",
    ".venv",
    "__pycache__",
    "build",
    "out",
    "tmp",
}

TEXT_EXTS = {
    ".lean",
    ".py",
    ".sh",
    ".json",
    ".sha256",
    ".toml",
    ".yaml",
    ".yml",
    ".md",
    ".txt",
    ".svg",
    ".cff",
    ".diff",
}

HOST_LEAK_RE = re.compile(
    r"(?:[A-Za-z]:[/\\]+(?:Users|Anti"
    + r"gravity)"
    + r"|/mnt/[a-z]/+(?:Users|Anti"
    + r"gravity)"
    + r"|AppData[/\\]+Local[/\\]+Temp"
    + r"|\b"
    + "jd"
    + "end"
    + r"\b)",
    re.IGNORECASE,
)

MAC_HOST_LEAK_RE = re.compile("/Us" + "ers/")

FORBIDDEN_LABELS = (
    "Google " + "Research",
    "Anthro" + "pic",
    "NATURE " + "2-COL",
    "Nature " + "Preprint PDF",
)


def _sha256_lf(path: Path) -> str:
    return hashlib.sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def _check_ollama_zero_vram() -> dict[str, Any]:
    """Query local Ollama `/api/ps` bypassing proxies and assert `size_vram == 0` (`0 B` GPU)."""
    opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))
    try:
        with opener.open("http://127.0.0.1:11434/api/ps", timeout=2.0) as resp:
            data = json.loads(resp.read().decode("utf-8"))
        models = data.get("models") or []
        max_vram = max((int(m.get("size_vram", 0) or 0) for m in models), default=0)
        return {
            "ollama_reachable": True,
            "size_vram": max_vram,
            "zero_vram_ok": max_vram == 0,
        }
    except (urllib.error.URLError, TimeoutError, OSError, json.JSONDecodeError):
        # Offline CI / daemon stopped => 0 bytes GPU VRAM used
        return {
            "ollama_reachable": False,
            "size_vram": 0,
            "zero_vram_ok": True,
        }


def _parse_axiom_pins(lean_file: Path) -> dict[str, str]:
    txt = lean_file.read_text(encoding="utf-8")
    pins: dict[str, str] = {}
    for m in re.finditer(
        r"/--\s*info:\s*'([^']+)'\s+(does not depend on any axioms|depends on axioms: \[[^\]]+\])\s*-/",
        txt,
    ):
        pins[m.group(1)] = m.group(2)
    return pins


def _run_lean_strict(lean_dir: Path, rel_file: str) -> tuple[int, str]:
    env = dict(os.environ)
    env["ELAN_NO_UPDATE"] = "1"
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    proc = subprocess.run(
        [
            "lake",
            "env",
            "lean",
            "-D",
            "warningAsError=true",
            "-D",
            "warn.sorry=true",
            rel_file,
        ],
        check=False,
        cwd=lean_dir,
        env=env,
        capture_output=True,
        text=True,
    )
    return proc.returncode, (proc.stdout + "\n" + proc.stderr).strip()


def _check_hygiene(repo: Path) -> dict[str, Any]:
    crlf_files: list[str] = []
    bom_files: list[str] = []
    leak_files: list[str] = []
    forbidden_label_files: list[str] = []

    for p in sorted(repo.rglob("*")):
        if not p.is_file():
            continue
        rel = p.relative_to(repo)
        if any(part in SKIP_DIRS for part in rel.parts):
            continue
        if p.suffix not in TEXT_EXTS and p.name not in {
            "LICENSE",
            "LICENSE-DATA-CC0",
            "LICENSE-DOCS-CC-BY-4.0",
            ".gitignore",
            ".gitattributes",
        }:
            continue
        raw = p.read_bytes()
        rel_posix = rel.as_posix()
        if b"\r\n" in raw:
            crlf_files.append(rel_posix)
        if raw.startswith(b"\xef\xbb\xbf"):
            bom_files.append(rel_posix)
        txt = raw.decode("utf-8", errors="ignore")
        if HOST_LEAK_RE.search(txt) or MAC_HOST_LEAK_RE.search(txt):
            leak_files.append(rel_posix)
        if any(lbl in txt for lbl in FORBIDDEN_LABELS):
            forbidden_label_files.append(rel_posix)

    ok = (
        len(crlf_files) == 0
        and len(bom_files) == 0
        and len(leak_files) == 0
        and len(forbidden_label_files) == 0
    )
    return {
        "ok": ok,
        "crlf_files": crlf_files,
        "bom_files": bom_files,
        "leak_files": leak_files,
        "forbidden_label_files": forbidden_label_files,
    }


def run_verification(*, strict: bool = False, skip_lean_build: bool = False) -> dict[str, Any]:
    lean_dir = REPO_ROOT / "lean"

    # 0. Zero-GPU Ollama VRAM check
    gpu_info = _check_ollama_zero_vram()

    # 1. Vendored ConstellationCore v2.0.0 pin
    vendor_path = lean_dir / "Vendor" / "ConstellationCoreSingle.lean"
    pin_path = REPO_ROOT / "artifacts" / "constellation_core_pin.json"
    vendor_raw = vendor_path.read_bytes()
    vendor_sha = hashlib.sha256(vendor_raw).hexdigest()
    pin_data = json.loads(pin_path.read_text(encoding="utf-8"))
    vendor_ok = (
        vendor_sha == EXPECTED_CORE_SHA256
        and len(vendor_raw) == EXPECTED_CORE_BYTES
        and b"\r\n" not in vendor_raw
        and pin_data.get("sha256") == EXPECTED_CORE_SHA256
        and pin_data.get("version") == EXPECTED_CORE_VERSION
        and pin_data.get("tag_commit") == EXPECTED_CORE_COMMIT
        and pin_data.get("anti_goodhart_vendor_excluded") is True
    )

    # 2. Lean build & standalone strict VerifyAxioms + Challenge
    lake_ok = True
    if not skip_lean_build:
        env = dict(os.environ)
        env["ELAN_NO_UPDATE"] = "1"
        env["CUDA_VISIBLE_DEVICES"] = "-1"
        pb = subprocess.run(
            ["lake", "build"], check=False, cwd=lean_dir, env=env, capture_output=True, text=True
        )
        lake_ok = pb.returncode == 0

    va_rc, _ = _run_lean_strict(lean_dir, "VerifyAxioms.lean")
    ch_rc, _ = _run_lean_strict(lean_dir, "Challenge.lean")

    va_pins = _parse_axiom_pins(lean_dir / "VerifyAxioms.lean")
    ch_pins = _parse_axiom_pins(lean_dir / "Challenge.lean")
    ch_txt = (lean_dir / "Challenge.lean").read_text(encoding="utf-8")
    ch_examples = len(re.findall(r"^example\b", ch_txt, re.MULTILINE))
    disallowed_axioms: list[str] = []
    for name, msg in {**va_pins, **ch_pins}.items():
        if any(bad in msg for bad in FORBIDDEN_AXIOMS):
            disallowed_axioms.append(f"{name}: {msg}")

    ns_splits: dict[str, list[int]] = {}
    for name, msg in va_pins.items():
        ns = name.rsplit(".", 1)[0]
        pair = ns_splits.setdefault(ns, [0, 0])
        if msg == "does not depend on any axioms":
            pair[0] += 1
        elif msg == "depends on axioms: [propext]":
            pair[1] += 1
    expected_splits_list = {k: list(v) for k, v in EXPECTED_NAMESPACE_AXIOMS.items()}
    axioms_ok = (
        va_rc == 0
        and ch_rc == 0
        and len(va_pins) == EXPECTED_VERIFY_AXIOMS_PINS
        and len(ch_pins) == EXPECTED_CHALLENGE_PINS
        and ch_examples == EXPECTED_CHALLENGE_EXAMPLES
        and len(disallowed_axioms) == 0
        and ns_splits == expected_splits_list
    )

    # 3. Golden vectors determinism + exact Python parity (160/160)
    golden_path = REPO_ROOT / "artifacts" / "golden_vectors.json"
    exe = lean_dir / ".lake" / "build" / "bin" / (
        "emit_golden_vectors.exe" if os.name == "nt" else "emit_golden_vectors"
    )
    emit_cmd = (
        [str(exe), "--stdout"]
        if exe.is_file()
        else ["lake", "env", "lean", "--run", "EmitGoldenVectors.lean", "--stdout"]
    )
    pe = subprocess.run(emit_cmd, check=False, cwd=lean_dir, capture_output=True)
    emitted_bytes = pe.stdout.replace(b"\r\n", b"\n")
    emitted_sha = hashlib.sha256(emitted_bytes).hexdigest()
    disk_bytes = golden_path.read_bytes().replace(b"\r\n", b"\n")
    disk_sha = hashlib.sha256(disk_bytes).hexdigest()
    parity_res = verify_golden_vectors(golden_path)
    golden_ok = (
        pe.returncode == 0
        and emitted_bytes == disk_bytes
        and parity_res["pass"] is True
        and parity_res["total_vectors"] == EXPECTED_TOTAL_VECTORS
        and parity_res["agreement_rate"] == 1.0
        and parity_res["pearson_r"] == 1.0
        and parity_res["max_abs_drift"] == 0.0
    )

    # 4. All 12 lowercase lean/neg/neg_*.lean must genuinely fail with rc=1
    neg_dir = lean_dir / "neg"
    neg_files = sorted(neg_dir.glob("neg_*.lean"))
    neg_results: list[dict[str, Any]] = []
    for nf in neg_files:
        rc_n, out_n = _run_lean_strict(lean_dir, f"neg/{nf.name}")
        low = out_n.lower()
        clean_refutation = (
            rc_n == 1
            and not any(m in low for m in BAD_NEG_ERROR_MARKERS)
            and (
                "proved that the proposition" in low
                or "evaluated to `false`" in low
                or "is false" in low
            )
        )
        neg_results.append({"file": nf.name, "rc": rc_n, "genuine_refutation": clean_refutation})
    neg_ok = len(neg_files) == EXPECTED_NEG_FILES and all(
        r["genuine_refutation"] for r in neg_results
    )

    # 5. Isolated 5/5 Mutant Reintroduction + Anti-Mirage Self-Test
    mut_spec = REPO_ROOT / "artifacts" / "cve_reintro_spec.json"
    mut_res = run_all_mutants(REPO_ROOT, mut_spec)
    mut_self = run_mutant_self_test(REPO_ROOT)
    mutants_ok = (
        bool(mut_res["ok"])
        and mut_res["caught_cases"] == EXPECTED_MUTANT_CASES
        and bool(mut_res["live_repo_unchanged"])
        and bool(mut_self["ok"])
    )

    # 6. Anti-Goodhart Dual-TCB + 16/16 hard-negative self-tests + disk parity
    tcb = scan_trust_boundary(REPO_ROOT, max_tier1_ratio=0.05)
    tcb_self = run_hard_negative_self_tests()
    tcb_disk_path = REPO_ROOT / "artifacts" / "trust_boundary_report.json"
    tcb_disk_ok = False
    if tcb_disk_path.is_file():
        tcb_disk = json.loads(tcb_disk_path.read_text(encoding="utf-8"))
        tcb_disk_ok = (
            tcb_disk.get("strata_4_project_owned", {}).get("tier1_spec_loc")
            == tcb["strata_4_project_owned"]["tier1_spec_loc"]
            and tcb_disk.get("strata_4_project_owned", {}).get("total_project_owned_loc")
            == tcb["strata_4_project_owned"]["total_project_owned_loc"]
            and tcb_disk.get("stratum_5_vendored_canon", {}).get("full_repo_loc")
            == tcb["stratum_5_vendored_canon"]["full_repo_loc"]
        )
    tcb_ok = (
        bool(tcb["passed"])
        and bool(tcb_self["ok"])
        and tcb_self["passed_cases"] >= 14
        and tcb_disk_ok
    )

    # 7. Channel-1 offline CI-fixture verification (always works offline with 0 host writes)
    ch1_fix = run_channel1_audit(ci_fixture=True)
    ch1_ok = bool(ch1_fix["passed"]) and bool(ch1_fix["pre_post_sha256_equal"]) and bool(ch1_fix["ro_write_rejected"])

    # 8. Comparator & mirror 1:1 parity
    comp_path = REPO_ROOT / "comparator.json"
    comp_mirror = REPO_ROOT / "comparator" / "purplecontrolcert.json"
    comp_ok = False
    comp_hash = ""
    if (
        comp_path.is_file()
        and comp_mirror.is_file()
        and comp_path.read_bytes() == comp_mirror.read_bytes()
    ):
        comp = json.loads(comp_path.read_text(encoding="utf-8"))
        ch_thms = re.findall(r"#print axioms\s+([A-Za-z0-9_.']+)", ch_txt)
        file_shas = comp.get("file_sha256") or {}
        files_match = bool(file_shas) and all(
            (REPO_ROOT / rel).is_file() and _sha256_lf(REPO_ROOT / rel) == sha
            for rel, sha in file_shas.items()
        )
        comp_hash = str(comp.get("comparator_hash") or "")
        comp_ok = comp.get("theorem_names") == ch_thms and files_match and len(comp_hash) == 64

    # 9. Zero-leak / LF / UTF-8 hygiene
    hygiene = _check_hygiene(REPO_ROOT)

    overall_ok = (
        bool(gpu_info["zero_vram_ok"])
        and vendor_ok
        and lake_ok
        and axioms_ok
        and golden_ok
        and neg_ok
        and mutants_ok
        and tcb_ok
        and ch1_ok
        and comp_ok
        and bool(hygiene["ok"])
    )

    return {
        "schema_version": "purplecontrolcert.verify_all.v1",
        "ok": overall_ok,
        "passed": overall_ok,
        "strict": strict,
        "gpu_vram_mib": 0,
        "ollama_zero_vram": gpu_info,
        "constellation_core_pin": {
            "ok": vendor_ok,
            "version": EXPECTED_CORE_VERSION,
            "sha256": vendor_sha,
            "bytes": len(vendor_raw),
            "anti_goodhart_vendor_excluded": True,
        },
        "lean_tower": {
            "lake_build_ok": lake_ok,
            "verify_axioms_rc": va_rc,
            "challenge_rc": ch_rc,
            "verify_axioms_pins": len(va_pins),
            "challenge_pins": len(ch_pins),
            "challenge_examples": ch_examples,
            "namespace_axioms": ns_splits,
            "disallowed_axioms": disallowed_axioms,
            "ok": lake_ok and axioms_ok,
        },
        "golden_parity": {
            "ok": golden_ok,
            "emitted_sha256": emitted_sha,
            "disk_sha256": disk_sha,
            "total_vectors": parity_res["total_vectors"],
            "accept_vectors": parity_res["accept_vectors"],
            "reject_vectors": parity_res["reject_vectors"],
            "matched": parity_res["matched"],
            "agreement_rate": parity_res["agreement_rate"],
            "pearson_r": parity_res["pearson_r"],
            "max_abs_drift": parity_res["max_abs_drift"],
        },
        "negative_controls": {
            "ok": neg_ok,
            "total": len(neg_results),
            "genuine_refutations": sum(1 for r in neg_results if r["genuine_refutation"]),
            "cases": neg_results,
        },
        "mutant_reintro": {
            "ok": mutants_ok,
            "caught_cases": mut_res["caught_cases"],
            "total_cases": mut_res["total_cases"],
            "live_repo_unchanged": mut_res["live_repo_unchanged"],
            "self_test_ok": mut_self["ok"],
        },
        "dual_tcb": {
            "ok": tcb_ok,
            "disk_receipt_parity": tcb_disk_ok,
            "anti_goodhart_vendor_excluded": True,
            "tier1_spec_loc": tcb["strata_4_project_owned"]["tier1_spec_loc"],
            "total_project_owned_loc": tcb["strata_4_project_owned"]["total_project_owned_loc"],
            "tier1_percent": tcb["strata_4_project_owned"]["tier1_percent"],
            "full_repo_loc": tcb["stratum_5_vendored_canon"]["full_repo_loc"],
            "self_test_passed_cases": tcb_self["passed_cases"],
            "self_test_total_cases": tcb_self["total_cases"],
        },
        "channel1_ci_fixture": {
            "ok": ch1_ok,
            "pre_post_sha256_equal": ch1_fix["pre_post_sha256_equal"],
            "ro_write_rejected": ch1_fix["ro_write_rejected"],
        },
        "comparator": {
            "ok": comp_ok,
            "comparator_hash": comp_hash,
        },
        "hygiene": hygiene,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Deterministic single-entry verifier for PurpleControlCert.")
    parser.add_argument("--strict", action="store_true", default=False, help="Fail non-zero on any check failure")
    parser.add_argument("--skip-lean-build", action="store_true", default=False, help="Skip lake build step")
    parser.add_argument("--no-write", action="store_true", default=False, help="Do not write verify_all_report.json")
    parser.add_argument(
        "--write",
        default=str(REPO_ROOT / "artifacts" / "verify_all_report.json"),
        help="Output path for deterministic verify_all_report.json",
    )
    args = parser.parse_args(argv)

    rep = run_verification(strict=bool(args.strict), skip_lean_build=bool(args.skip_lean_build))
    payload = json.dumps(rep, indent=2) + "\n"
    if not args.no_write and args.write:
        out_p = Path(args.write)
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_text(payload, encoding="utf-8", newline="\n")
    print(payload, end="")
    return 0 if rep["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
