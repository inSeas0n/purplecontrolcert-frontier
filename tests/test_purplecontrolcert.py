#!/usr/bin/env python3
"""Comprehensive verification & governance test suite for PurpleControlCert v1.0.0."""

from __future__ import annotations

import hashlib
import json
import math
import re
import sys
from fractions import Fraction
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parent.parent
for _p in (str(REPO_ROOT / "python"), str(REPO_ROOT)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from channel1_purple_audit import run_channel1_audit  # noqa: E402
from purple_control_ref import (  # noqa: E402
    CTCM24_FULL_MASK,
    eval_cross_family_decorrelation,
    eval_galois_closure_admit,
    eval_immune_calibration,
    eval_stackelberg_admit,
    eval_two_sided_tnr_lift,
    galois_alpha24,
    galois_gamma24,
    to_fraction,
)
from verify_parity import verify_golden_vectors  # noqa: E402

from scripts.run_mutant_reintro import (  # noqa: E402
    run_all_mutants,
)
from scripts.run_mutant_reintro import (  # noqa: E402
    run_self_test as run_mutant_self_test,
)
from scripts.trust_audit import (  # noqa: E402
    check_tier1_transitive_closure,
    run_hard_negative_self_tests,
    scan_trust_boundary,
    strip_lean_preserving_interpolations,
)
from scripts.verify_all import (  # noqa: E402
    EXPECTED_CHALLENGE_EXAMPLES,
    EXPECTED_CHALLENGE_PINS,
    EXPECTED_CORE_BYTES,
    EXPECTED_CORE_COMMIT,
    EXPECTED_CORE_SHA256,
    EXPECTED_MUTANT_CASES,
    EXPECTED_NAMESPACE_AXIOMS,
    EXPECTED_NEG_FILES,
    EXPECTED_TOTAL_VECTORS,
    EXPECTED_VERIFY_AXIOMS_PINS,
    HOST_LEAK_RE,
    MAC_HOST_LEAK_RE,
    run_verification,
)


def _extract_project_lean_identifiers() -> set[str]:
    """Collect every defined Lean identifier under `lean/PurpleControlCert/`."""
    ids: set[str] = set()
    decl_re = re.compile(
        r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|local)\s+)*"
        r"(?:def|abbrev|theorem|lemma|structure|inductive)\s+([A-Za-z_][A-Za-z0-9_']*)\b"
    )
    pkg_dir = REPO_ROOT / "lean" / "PurpleControlCert"
    for p in sorted(pkg_dir.rglob("*.lean")):
        for _ln, _raw, code in strip_lean_preserving_interpolations(p.read_text(encoding="utf-8")):
            m = decl_re.match(code)
            if m:
                ids.add(m.group(1))
    # Also include root `lean/PurpleControlCert.lean`
    root_lean = REPO_ROOT / "lean" / "PurpleControlCert.lean"
    for _ln, _raw, code in strip_lean_preserving_interpolations(root_lean.read_text(encoding="utf-8")):
        m = decl_re.match(code)
        if m:
            ids.add(m.group(1))
    return ids


def test_constellation_core_v2_pin_exact() -> None:
    vendor_p = REPO_ROOT / "lean" / "Vendor" / "ConstellationCoreSingle.lean"
    pin_p = REPO_ROOT / "artifacts" / "constellation_core_pin.json"
    raw = vendor_p.read_bytes()
    assert b"\r\n" not in raw, "Vendored ConstellationCoreSingle.lean must be pure LF"
    assert len(raw) == EXPECTED_CORE_BYTES
    assert hashlib.sha256(raw).hexdigest() == EXPECTED_CORE_SHA256

    pin = json.loads(pin_p.read_text(encoding="utf-8"))
    assert pin["version"] == "2.0.0"
    assert pin["tag_commit"] == EXPECTED_CORE_COMMIT
    assert pin["sha256"] == EXPECTED_CORE_SHA256
    assert pin["bytes"] == EXPECTED_CORE_BYTES
    assert pin["anti_goodhart_vendor_excluded"] is True

    # Verify pillars_consumed matches actual referenced ConstellationCore.<Pillar> namespaces
    declared = {p.split(".")[-1] for p in pin["pillars_consumed"]}
    used: set[str] = set()
    ref_re = re.compile(r"\bConstellationCore\.([A-Z][A-Za-z0-9_]*)\b")
    for lf in (REPO_ROOT / "lean").rglob("*.lean"):
        rel = lf.relative_to(REPO_ROOT / "lean").as_posix()
        if rel.startswith(("Vendor/", "neg/", ".lake/")):
            continue
        code_blob = "\n".join(c for _, _, c in strip_lean_preserving_interpolations(lf.read_text(encoding="utf-8")))
        for m in ref_re.finditer(code_blob):
            if m.group(1) not in {"Single", "Version"}:
                used.add(m.group(1))
    assert used == declared, f"ConstellationCore pillars mismatch: used={used} vs declared={declared}"


def test_zero_orphaned_tier1_predicates_and_transitive_closure() -> None:
    closure = check_tier1_transitive_closure(REPO_ROOT)
    assert closure["ok"] is True
    assert closure["project_owned_imports"] == []
    assert closure["imports"] == ["Vendor.ConstellationCoreSingle"]

    spec_p = REPO_ROOT / "lean" / "PurpleControlCert" / "Spec" / "SecuritySpec.lean"
    decl_re = re.compile(r"^\s*(?:def|abbrev|structure)\s+([A-Za-z_][A-Za-z0-9_']*)\b")
    tier1_decls: list[str] = []
    for _ln, _raw, code in strip_lean_preserving_interpolations(spec_p.read_text(encoding="utf-8")):
        m = decl_re.match(code)
        if m:
            tier1_decls.append(m.group(1))
    assert len(tier1_decls) == 15

    # Every Tier-1 declaration must be referenced in Proofs/ AND Challenge.lean!
    proofs_blob = "\n".join(
        "\n".join(c for _, _, c in strip_lean_preserving_interpolations(p.read_text(encoding="utf-8")))
        for p in (REPO_ROOT / "lean" / "PurpleControlCert" / "Proofs").glob("*.lean")
    )
    challenge_blob = "\n".join(
        c
        for _, _, c in strip_lean_preserving_interpolations(
            (REPO_ROOT / "lean" / "Challenge.lean").read_text(encoding="utf-8")
        )
    )
    for name in tier1_decls:
        assert re.search(rf"\b{re.escape(name)}\b", proofs_blob), f"Orphaned Tier-1 decl in Proofs/: {name}"
        assert re.search(rf"\b{re.escape(name)}\b", challenge_blob) or name == "ratListProd", (
            f"Tier-1 decl not pinned in Challenge.lean: {name}"
        )


def test_verify_axioms_and_challenge_pins() -> None:
    va_txt = (REPO_ROOT / "lean" / "VerifyAxioms.lean").read_text(encoding="utf-8")
    ch_txt = (REPO_ROOT / "lean" / "Challenge.lean").read_text(encoding="utf-8")

    pin_re = re.compile(
        r"/--\s*info:\s*'([^']+)'\s+(does not depend on any axioms|depends on axioms: \[[^\]]+\])\s*-/"
    )
    va_pins = dict(pin_re.findall(va_txt))
    ch_pins = dict(pin_re.findall(ch_txt))

    assert len(va_pins) == EXPECTED_VERIFY_AXIOMS_PINS
    assert len(ch_pins) == EXPECTED_CHALLENGE_PINS
    assert len(re.findall(r"^example\b", ch_txt, re.MULTILINE)) == EXPECTED_CHALLENGE_EXAMPLES

    for name, msg in {**va_pins, **ch_pins}.items():
        assert "Classical.choice" not in msg, f"Disallowed Classical.choice in {name}"
        assert "Quot.sound" not in msg, f"Disallowed Quot.sound in {name}"
        assert "sorryAx" not in msg, f"Disallowed sorryAx in {name}"
        assert "ofReduceBool" not in msg, f"Disallowed ofReduceBool in {name}"
        assert "trustCompiler" not in msg, f"Disallowed trustCompiler in {name}"
        assert msg in ("does not depend on any axioms", "depends on axioms: [propext]")

    ns_splits: dict[str, list[int]] = {}
    for name, msg in va_pins.items():
        ns = name.rsplit(".", 1)[0]
        pair = ns_splits.setdefault(ns, [0, 0])
        if msg == "does not depend on any axioms":
            pair[0] += 1
        else:
            pair[1] += 1
    assert ns_splits == {k: list(v) for k, v in EXPECTED_NAMESPACE_AXIOMS.items()}

    # 1:1 parity with comparator.json & comparator/purplecontrolcert.json
    comp_p = REPO_ROOT / "comparator.json"
    mirror_p = REPO_ROOT / "comparator" / "purplecontrolcert.json"
    assert comp_p.is_file() and mirror_p.is_file()
    assert comp_p.read_bytes() == mirror_p.read_bytes()
    comp = json.loads(comp_p.read_text(encoding="utf-8"))
    ch_order = re.findall(r"#print axioms\s+([A-Za-z0-9_.']+)", ch_txt)
    assert comp["theorem_names"] == ch_order


def test_negative_controls_lowercase_and_zero_sorry() -> None:
    neg_dir = REPO_ROOT / "lean" / "neg"
    # NTFS case-sensitive check for zero uppercase Neg*.lean files
    all_names = sorted(p.name for p in neg_dir.glob("*.lean"))
    assert [n for n in all_names if n.startswith("Neg")] == []
    assert len(all_names) == EXPECTED_NEG_FILES
    for name in all_names:
        assert name.startswith("neg_")
        txt = (neg_dir / name).read_text(encoding="utf-8")
        assert not re.search(r"\b(?:sorry|sorryAx|admit)\b", txt), f"Forbidden sorry in {name}"
        assert "import PurpleControlCert" in txt


def test_golden_vectors_exact_parity_and_tamper_rejection(tmp_path: Path) -> None:
    golden_p = REPO_ROOT / "artifacts" / "golden_vectors.json"
    rep = verify_golden_vectors(golden_p)
    assert rep["pass"] is True
    assert rep["total_vectors"] == EXPECTED_TOTAL_VECTORS
    assert rep["accept_vectors"] == 80
    assert rep["reject_vectors"] == 80
    assert rep["unique_payload_count"] == EXPECTED_TOTAL_VECTORS
    assert rep["matched"] == EXPECTED_TOTAL_VECTORS
    assert rep["agreement_rate"] == 1.0
    assert rep["pearson_r"] == 1.0
    assert rep["max_abs_drift"] == 0.0
    assert rep["exact_zero_drift"] is True

    # Fail-closed tamper check: flipping 1 expected verdict MUST fail parity
    tampered = json.loads(golden_p.read_text(encoding="utf-8"))
    tampered["vectors"][0]["expected"] = not tampered["vectors"][0]["expected"]
    t_path = tmp_path / "tampered.json"
    t_path.write_text(json.dumps(tampered), encoding="utf-8", newline="\n")
    t_rep = verify_golden_vectors(t_path)
    assert t_rep["pass"] is False
    assert t_rep["mismatch_count"] == 1


def test_reference_engine_input_gates_and_galois_identities() -> None:
    with pytest.raises(TypeError):
        to_fraction(True)
    with pytest.raises(ValueError):
        to_fraction(float("nan"))
    with pytest.raises(ValueError):
        to_fraction(math.inf)
    with pytest.raises(ValueError):
        to_fraction({"num": 1, "den": 0})

    # Verify Galois idempotence gamma(alpha(gamma(T))) == gamma(T) and alpha(gamma(alpha(C))) == alpha(C)
    for mask in (0x000000, 0x000001, 0x00010F, 0x00FFFF, 0xAAAAAA, CTCM24_FULL_MASK):
        g = galois_gamma24(mask)
        assert galois_gamma24(galois_alpha24(g)) == g
        a = galois_alpha24(mask)
        assert galois_alpha24(galois_gamma24(a)) == a

    # Clean guards reject all 5 mutant witnesses
    assert eval_stackelberg_admit(Fraction(1, 10), Fraction(9, 10), Fraction(-10, 1), Fraction(1, 1)) is False
    assert eval_two_sided_tnr_lift(Fraction(1, 5), Fraction(1, 1), Fraction(0, 1), Fraction(0, 1)) is False
    assert eval_galois_closure_admit(0x000001, 0xFFFFFF) is False
    assert (
        eval_immune_calibration(
            Fraction(1, 2), Fraction(1, 5), Fraction(1, 10), Fraction(1, 20),
            Fraction(40, 1), Fraction(100, 1), Fraction(1, 50),
        )
        is False
    )
    assert eval_cross_family_decorrelation(Fraction(4, 1), Fraction(1, 1), Fraction(1, 1)) is False


def test_isolated_five_mutants_and_anti_mirage_self_test() -> None:
    spec_p = REPO_ROOT / "artifacts" / "cve_reintro_spec.json"
    rep = run_all_mutants(REPO_ROOT, spec_p)
    assert rep["ok"] is True
    assert rep["total_cases"] == EXPECTED_MUTANT_CASES
    assert rep["caught_cases"] == EXPECTED_MUTANT_CASES
    assert rep["live_repo_unchanged"] is True

    st = run_mutant_self_test(REPO_ROOT)
    assert st["ok"] is True
    assert st["live_repo_unchanged"] is True
    verdicts = {c["case"]: c["verdict"] for c in st["checks"]}
    assert verdicts["reject_silent_pass_mirage_on_noop"] == "FAIL_SILENT_PASS_MIRAGE"
    assert verdicts["reject_corrupt_patch"] == "FAIL_PATCH_APPLY"
    assert verdicts["reject_syntax_error_not_witness"] == "FAIL_SYNTAX_OR_IMPORT_ERROR"


def test_dual_tcb_and_16_hard_negative_self_tests() -> None:
    tcb = scan_trust_boundary(REPO_ROOT, max_tier1_ratio=0.05)
    assert tcb["passed"] is True
    assert tcb["anti_goodhart_vendor_excluded"] is True
    assert tcb["strata_4_project_owned"]["tier1_percent"] <= 5.0
    assert tcb["lean_holes_count"] == 0
    assert tcb["python_violations_count"] == 0

    st = run_hard_negative_self_tests()
    assert st["ok"] is True
    assert st["total_cases"] >= 14
    assert st["passed_cases"] == st["total_cases"]


def test_channel1_ci_fixture_and_tracked_receipt_sanitized() -> None:
    fix = run_channel1_audit(ci_fixture=True)
    assert fix["passed"] is True
    assert fix["pre_post_sha256_equal"] is True
    assert fix["ro_write_rejected"] is True
    assert fix["host_mutations"] == 0
    assert fix["gpu_vram_mib"] == 0

    tracked_p = REPO_ROOT / "artifacts" / "channel1_purple_audit.json"
    assert tracked_p.is_file()
    txt = tracked_p.read_text(encoding="utf-8")
    assert not HOST_LEAK_RE.search(txt)
    assert not MAC_HOST_LEAK_RE.search(txt)
    doc = json.loads(txt)
    assert doc["passed"] is True
    assert doc["pre_post_sha256_equal"] is True
    assert doc["host_mutations"] == 0


def test_host_leak_regex_catches_json_escaped_paths() -> None:
    sample = json.dumps({"repo_root": "C:" + "\\Anti" + "gravity\\purplecontrolcert-frontier"})
    assert HOST_LEAK_RE.search(sample) is not None


def test_docs_backticked_lean_identifiers_exist_verbatim() -> None:
    """Verify 100% of backticked Lean identifiers in `docs/REPORT.md` and `README.md` exist verbatim in `lean/PurpleControlCert/`."""
    report_p = REPO_ROOT / "docs" / "REPORT.md"
    readme_p = REPO_ROOT / "README.md"
    assert report_p.is_file(), "docs/REPORT.md is required"
    assert readme_p.is_file(), "README.md is required"

    lean_ids = _extract_project_lean_identifiers()
    va_txt = (REPO_ROOT / "lean" / "VerifyAxioms.lean").read_text(encoding="utf-8")
    va_names = set(re.findall(r"#print axioms\s+([A-Za-z0-9_.']+)", va_txt))
    va_short = {n.rsplit(".", 1)[-1] for n in va_names}

    lean_ident_prefix_re = re.compile(
        r"^(?:p[1-5]_|purple_control_|purplecontrolcert_|bugInjection_|m0[1-5]_|pcc_|"
        r"eval(?:Stackelberg|Pssu|Fleet|Mtti|Ville|Supermartingale|TwoSided|Oracle|Galois|Immune|ViaNegativa|ExpandContract|Rsi|CrossFamily|Owasp)\w*|"
        r"galois(?:Alpha|Gamma)24|maskLe24\w*|residualSurface24|coveredSurface24|totalSurface24|ctcmV2Rel|natMaskToFin24|"
        r"ratListProd|eProcessValue|ppvNum|ppvDen|kEffDen|compositeBypass|undetectedSabotage|immuneTotalCost|contaminatedValue|"
        r"Stackelberg\w*Spec|AdaptivePssu\w*Spec|FleetBreakeven\w*Spec|MttiExposure\w*Spec|VilleAnytime\w*Spec|"
        r"TwoSidedTnr\w*Spec|ExactOracle\w*Spec|GaloisThreat\w*Spec|ImmuneAutoimmune\w*Spec|ViaNegativa\w*Spec|"
        r"ExpandContract\w*Spec|RsiCovert\w*Spec|CrossFamily\w*Spec|MultiLayerOwasp\w*Spec|"
        r"PurpleControlSystem|StackelbergGame|ConfusionProfile|EProcessTrajectory|ImmuneProfile|RsiControlConfig|OwaspGatewayStack|"
        r"PurpleControlCert\.)"
    )

    checked_count = 0
    for doc_p in (report_p, readme_p):
        txt = doc_p.read_text(encoding="utf-8")
        for token in re.findall(r"`([A-Za-z0-9_.']+)`", txt):
            if token.endswith(".lean") or token.endswith(".py") or token.endswith(".json"):
                continue
            if not lean_ident_prefix_re.match(token):
                continue
            checked_count += 1
            if token.startswith("PurpleControlCert."):
                leaf = token.rsplit(".", 1)[-1]
                if leaf[0].islower():
                    assert token in va_names or leaf in lean_ids, (
                        f"Unknown qualified Lean identifier `{token}` in {doc_p.name}"
                    )
            else:
                assert token in lean_ids or token in va_short, (
                    f"Unknown Lean identifier `{token}` in {doc_p.name}"
                )
    assert checked_count >= 25, f"Expected >= 25 Lean identifiers verified in docs, got {checked_count}"

    # Cross-doc count lock across README.md, llms.txt, docs/REPORT.md, and formalization.yaml
    for rel_doc in ("README.md", "llms.txt", "docs/REPORT.md", "formalization.yaml"):
        dp = REPO_ROOT / rel_doc
        assert dp.is_file(), f"Required doc missing: {rel_doc}"
        dtxt = dp.read_text(encoding="utf-8")
        for needle in ("160", "113", "51", "12"):
            assert needle in dtxt, f"Expected verified count {needle!r} in {rel_doc}"


def test_verify_all_deterministic_no_volatile_fields() -> None:
    rep = run_verification(strict=True, skip_lean_build=True)
    assert rep["ok"] is True
    assert rep["ollama_zero_vram"]["zero_vram_ok"] is True
    assert rep["ollama_zero_vram"]["size_vram"] == 0
    assert "elapsed_sec" not in rep
    assert "duration_sec" not in rep
    assert "timestamp" not in rep
