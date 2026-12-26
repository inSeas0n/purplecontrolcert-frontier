#!/usr/bin/env python3
"""Isolated `TemporaryDirectory()` mutant-reintroduction runner (`M01`..`M05`, `ESC-08` compliant).

Copies the project into a disposable `TemporaryDirectory()`, verifies `git apply`,
runs `scripts/run_py_witness.py --case M0k`, asserts `rc != 0` with the
canonical `WITNESS_M0k_*` token (`PASS_BUG_CAUGHT`, failing closed with
`FAIL_SILENT_PASS_MIRAGE` on `rc == 0`), and confirms `live_repo_unchanged == true`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

SKIP_COPY = {
    ".git",
    ".lake",
    "__pycache__",
    ".pytest_cache",
    ".ruff_cache",
    ".venv",
    "build",
    "out",
    "tmp",
}


def _snapshot_tree(root: Path) -> dict[str, tuple[int, int]]:
    snap: dict[str, tuple[int, int]] = {}
    for p in sorted(root.rglob("*")):
        if not p.is_file():
            continue
        rel = p.relative_to(root)
        if any(part in SKIP_COPY for part in rel.parts):
            continue
        st = p.stat()
        snap[rel.as_posix()] = (st.st_mtime_ns, st.st_size)
    return snap


def _sha256_lf(path: Path) -> str:
    return hashlib.sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def _copy_ignore(_src: str, names: list[str]) -> set[str]:
    return {n for n in names if n in SKIP_COPY}


def _run_single_isolated_case(
    repo: Path,
    case_id: str,
    patch_bytes: bytes,
    expected_token: str,
    verifier_cmd: list[str],
    expected_sha: str | None = None,
) -> dict[str, Any]:
    actual_sha = hashlib.sha256(patch_bytes.replace(b"\r\n", b"\n")).hexdigest()
    if expected_sha is not None and actual_sha != expected_sha.lower():
        return {
            "case_id": case_id,
            "passed": False,
            "verdict": "FAIL_PATCH_HASH_MISMATCH",
            "returncode": None,
            "expected_token": expected_token,
            "detail": f"patch sha mismatch: {actual_sha} != {expected_sha}",
        }

    with tempfile.TemporaryDirectory(prefix=f"pcc_mut_{case_id}_") as td:
        tmp_repo = Path(td) / repo.name
        shutil.copytree(repo, tmp_repo, ignore=_copy_ignore)

        if patch_bytes.strip():
            diff_file = Path(td) / f"{case_id}.diff"
            diff_file.write_bytes(patch_bytes.replace(b"\r\n", b"\n"))
            chk = subprocess.run(
                ["git", "apply", "--ignore-whitespace", "--check", str(diff_file)],
                cwd=tmp_repo,
                capture_output=True,
                text=True,
                check=False,
            )
            if chk.returncode != 0:
                return {
                    "case_id": case_id,
                    "passed": False,
                    "verdict": "FAIL_PATCH_APPLY",
                    "returncode": chk.returncode,
                    "expected_token": expected_token,
                    "detail": (chk.stderr or chk.stdout).strip()[:240],
                }
            app = subprocess.run(
                ["git", "apply", "--ignore-whitespace", "--whitespace=nowarn", str(diff_file)],
                cwd=tmp_repo,
                capture_output=True,
                text=True,
                check=False,
            )
            if app.returncode != 0:
                return {
                    "case_id": case_id,
                    "passed": False,
                    "verdict": "FAIL_PATCH_APPLY",
                    "returncode": app.returncode,
                    "expected_token": expected_token,
                    "detail": (app.stderr or app.stdout).strip()[:240],
                }

        cmd = [sys.executable if c == "python" else c for c in verifier_cmd]
        env = dict(os.environ)
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        env["PYTHONUTF8"] = "1"
        env["CUDA_VISIBLE_DEVICES"] = "-1"
        proc = subprocess.run(
            cmd,
            cwd=tmp_repo,
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        combined = (proc.stdout + "\n" + proc.stderr).strip()

        if proc.returncode == 0:
            return {
                "case_id": case_id,
                "passed": False,
                "verdict": "FAIL_SILENT_PASS_MIRAGE",
                "returncode": 0,
                "expected_token": expected_token,
                "detail": "Mutated code exited 0 (silent pass mirage rejected fail-closed).",
            }
        if "SYNTAX_OR_IMPORT_ERROR_NOT_WITNESS" in combined:
            return {
                "case_id": case_id,
                "passed": False,
                "verdict": "FAIL_SYNTAX_OR_IMPORT_ERROR",
                "returncode": proc.returncode,
                "expected_token": expected_token,
                "detail": combined[:240],
            }
        if expected_token not in combined:
            return {
                "case_id": case_id,
                "passed": False,
                "verdict": "FAIL_MISSING_WITNESS_TOKEN",
                "returncode": proc.returncode,
                "expected_token": expected_token,
                "detail": f"Expected token {expected_token!r} missing from stderr/stdout.",
            }

        return {
            "case_id": case_id,
            "passed": True,
            "verdict": "PASS_BUG_CAUGHT",
            "returncode": proc.returncode,
            "expected_token": expected_token,
            "patch_sha256": actual_sha,
        }


def run_all_mutants(repo_root: Path, spec_path: Path) -> dict[str, Any]:
    """Run all 5 isolated mutants declared in `artifacts/cve_reintro_spec.json`."""
    repo = repo_root.resolve()
    spec = json.loads(spec_path.read_text(encoding="utf-8"))
    cases = spec.get("cases") or []
    pre_snap = _snapshot_tree(repo)

    results: list[dict[str, Any]] = []
    for item in cases:
        cid = str(item["case_id"])
        patch_rel = str(item["patch"])
        patch_p = repo / patch_rel
        expected_tokens = list(item.get("expected_tokens") or [])
        token = str(expected_tokens[0]) if expected_tokens else ""
        cmd = [str(x) for x in item["verifier_cmd"]]
        exp_sha = item.get("patch_sha256")
        res = _run_single_isolated_case(
            repo,
            cid,
            patch_p.read_bytes(),
            token,
            cmd,
            expected_sha=str(exp_sha) if exp_sha else None,
        )
        results.append(res)

    post_snap = _snapshot_tree(repo)
    live_unchanged = pre_snap == post_snap
    caught = sum(1 for r in results if r["verdict"] == "PASS_BUG_CAUGHT")
    all_ok = live_unchanged and len(results) == 5 and caught == 5
    return {
        "schema_version": "purplecontrolcert.mutant_reintro.v1",
        "ok": all_ok,
        "passed": all_ok,
        "total_cases": len(results),
        "caught_cases": caught,
        "live_repo_unchanged": live_unchanged,
        "cases": results,
    }


def run_self_test(repo_root: Path) -> dict[str, Any]:
    """Hard-negative anti-mirage self-tests for the mutant reintro runner."""
    repo = repo_root.resolve()
    pre_snap = _snapshot_tree(repo)
    checks: list[dict[str, Any]] = []

    # 1. Benign no-op patch MUST fail closed with FAIL_SILENT_PASS_MIRAGE (rc == 0)
    noop = _run_single_isolated_case(
        repo,
        "SELFTEST_NOOP",
        b"",
        "WITNESS_M01_STACKELBERG_BREACH_GUARD",
        ["python", "-B", "scripts/run_py_witness.py", "--case", "M01"],
    )
    checks.append(
        {
            "case": "reject_silent_pass_mirage_on_noop",
            "passed": (not noop["passed"]) and noop["verdict"] == "FAIL_SILENT_PASS_MIRAGE",
            "verdict": noop["verdict"],
        }
    )

    # 2. Corrupt diff MUST fail closed with FAIL_PATCH_APPLY
    corrupt = _run_single_isolated_case(
        repo,
        "SELFTEST_CORRUPT",
        b"--- a/python/purple_control_ref.py\n+++ b/python/purple_control_ref.py\n@@ -1,1 +1,1 @@\n-NONEXISTENT_LINE\n+BROKEN\n",
        "WITNESS_M01_STACKELBERG_BREACH_GUARD",
        ["python", "-B", "scripts/run_py_witness.py", "--case", "M01"],
    )
    checks.append(
        {
            "case": "reject_corrupt_patch",
            "passed": (not corrupt["passed"]) and corrupt["verdict"] == "FAIL_PATCH_APPLY",
            "verdict": corrupt["verdict"],
        }
    )

    # 3. Syntax-breaking patch MUST fail closed with FAIL_SYNTAX_OR_IMPORT_ERROR (never spoof WITNESS)
    ref_lines = (repo / "python" / "purple_control_ref.py").read_text(encoding="utf-8").splitlines()
    start_ln = len(ref_lines) - 2
    bad_syntax_diff = (
        "--- a/python/purple_control_ref.py\n"
        "+++ b/python/purple_control_ref.py\n"
        f"@@ -{start_ln},3 +{start_ln},4 @@\n"
        f" {ref_lines[-3]}\n"
        f" {ref_lines[-2]}\n"
        f" {ref_lines[-1]}\n"
        "+def broken_syntax(:\n"
    ).encode()
    syn = _run_single_isolated_case(
        repo,
        "SELFTEST_SYNTAX",
        bad_syntax_diff,
        "WITNESS_M01_STACKELBERG_BREACH_GUARD",
        ["python", "-B", "scripts/run_py_witness.py", "--case", "M01"],
    )
    checks.append(
        {
            "case": "reject_syntax_error_not_witness",
            "passed": (not syn["passed"]) and syn["verdict"] == "FAIL_SYNTAX_OR_IMPORT_ERROR",
            "verdict": syn["verdict"],
        }
    )

    post_snap = _snapshot_tree(repo)
    live_unchanged = pre_snap == post_snap
    all_ok = live_unchanged and all(c["passed"] for c in checks)
    return {
        "schema_version": "purplecontrolcert.mutant_reintro_selftest.v1",
        "ok": all_ok,
        "passed": all_ok,
        "live_repo_unchanged": live_unchanged,
        "checks": checks,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Run isolated TemporaryDirectory() mutant reintroduction M01..M05."
    )
    parser.add_argument(
        "--spec",
        default=str(REPO_ROOT / "artifacts" / "cve_reintro_spec.json"),
        help="Path to cve_reintro_spec.json",
    )
    parser.add_argument(
        "--self-test",
        action="store_true",
        default=False,
        help="Run anti-mirage self-tests (noop, corrupt patch, syntax error)",
    )
    parser.add_argument("--write", default="", help="Optional path to write JSON receipt")
    parser.add_argument("--pretty", action="store_true", default=False, help="Pretty-print JSON")
    args = parser.parse_args(argv)

    rep = run_self_test(REPO_ROOT) if args.self_test else run_all_mutants(REPO_ROOT, Path(args.spec))
    payload = json.dumps(rep, indent=2 if args.pretty else None) + "\n"
    if args.write:
        out_p = Path(args.write)
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_text(payload, encoding="utf-8", newline="\n")
    print(payload, end="")
    return 0 if rep["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
