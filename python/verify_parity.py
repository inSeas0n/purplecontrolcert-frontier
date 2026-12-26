#!/usr/bin/env python3
"""Exact-rational Lean-to-Python golden-vector parity verifier (`ESC-09` compliant).

Verifies all `>= 160` accept+reject vectors emitted by `lean/EmitGoldenVectors.lean`
against zero-dependency `python/purple_control_ref.py`, enforcing:
- both accept (`expected == true`) and reject (`expected == false`) rows tested
- unique parameter payloads (`unique_payload_count == total_vectors`)
- exact boolean verdict agreement (`agreement_rate == 1.0`, exact integer `pearson_r == 1.0`)
- exact `Fraction` metric equality (`max_abs_drift == 0.0`)
"""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
for _p in (str(REPO_ROOT / "python"), str(REPO_ROOT)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from purple_control_ref import (  # noqa: E402
    evaluate_golden_vector,
    exact_binary_pearson_r,
    exact_metric_drift,
)


def verify_golden_vectors(golden_path: Path) -> dict[str, Any]:
    """Verify every accept and reject golden vector against `purple_control_ref.py`."""
    raw = golden_path.read_bytes().replace(b"\r\n", b"\n")
    doc = json.loads(raw.decode("utf-8"))
    vectors = doc.get("vectors")
    if not isinstance(vectors, list) or len(vectors) == 0:
        raise ValueError("golden_vectors.json must contain a non-empty 'vectors' list")

    expected_bits: list[int] = []
    observed_bits: list[int] = []
    seen_payloads: set[str] = set()
    by_family: dict[str, dict[str, int]] = {}
    mismatches: list[dict[str, Any]] = []
    max_drift = Fraction(0, 1)
    accept_count = 0
    reject_count = 0

    for vec in vectors:
        vid = str(vec["id"])
        fam = str(vec["family"])
        expected_ok = bool(vec["expected"])
        if expected_ok:
            accept_count += 1
        else:
            reject_count += 1

        payload_key = json.dumps({"family": fam, "params": vec["params"]}, sort_keys=True)
        seen_payloads.add(payload_key)

        obs_ok, obs_metric = evaluate_golden_vector(vec)
        drift = exact_metric_drift(vec["expected_metric"], obs_metric)
        if drift > max_drift:
            max_drift = drift

        expected_bits.append(1 if expected_ok else 0)
        observed_bits.append(1 if obs_ok else 0)

        fstat = by_family.setdefault(fam, {"total": 0, "matched": 0, "accept": 0, "reject": 0})
        fstat["total"] += 1
        if expected_ok:
            fstat["accept"] += 1
        else:
            fstat["reject"] += 1

        if obs_ok == expected_ok and drift == 0:
            fstat["matched"] += 1
        else:
            mismatches.append(
                {
                    "id": vid,
                    "family": fam,
                    "expected": expected_ok,
                    "observed": obs_ok,
                    "drift": str(drift),
                }
            )

    total = len(vectors)
    matched = total - len(mismatches)
    agreement_rate = matched / total if total > 0 else 0.0
    pearson_r = exact_binary_pearson_r(expected_bits, observed_bits)
    max_abs_drift = float(max_drift)
    unique_payload_count = len(seen_payloads)

    passed = (
        total >= 160
        and accept_count > 0
        and reject_count > 0
        and unique_payload_count == total
        and matched == total
        and agreement_rate == 1.0
        and pearson_r == 1.0
        and max_abs_drift == 0.0
        and max_drift == Fraction(0, 1)
    )

    return {
        "schema_version": "purplecontrolcert.parity_receipt.v1",
        "ok": passed,
        "pass": passed,
        "golden_vectors_sha256": hashlib.sha256(raw).hexdigest(),
        "total_vectors": total,
        "accept_vectors": accept_count,
        "reject_vectors": reject_count,
        "unique_payload_count": unique_payload_count,
        "matched": matched,
        "mismatch_count": len(mismatches),
        "agreement_rate": agreement_rate,
        "pearson_r": pearson_r,
        "max_abs_drift": max_abs_drift,
        "exact_zero_drift": max_drift == Fraction(0, 1),
        "by_family": dict(sorted(by_family.items())),
        "mismatches": mismatches,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Verify Lean-emitted accept+reject golden vectors against python/purple_control_ref.py."
    )
    parser.add_argument(
        "--golden",
        default=str(REPO_ROOT / "artifacts" / "golden_vectors.json"),
        help="Path to Lean-emitted golden_vectors.json",
    )
    parser.add_argument(
        "--write",
        default=str(REPO_ROOT / "artifacts" / "parity_receipt.json"),
        help="Path to write parity receipt JSON (ignored when --no-write is set)",
    )
    parser.add_argument(
        "--no-write",
        action="store_true",
        default=False,
        help="Do not write parity receipt to disk; print JSON to stdout only",
    )
    parser.add_argument(
        "--strict",
        action="store_true",
        default=False,
        help="Exit non-zero if any vector fails parity or drift is non-zero",
    )
    args = parser.parse_args(argv)

    rep = verify_golden_vectors(Path(args.golden))
    payload = json.dumps(rep, indent=2) + "\n"
    if not args.no_write and args.write:
        out_p = Path(args.write)
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_text(payload, encoding="utf-8", newline="\n")
    print(payload, end="")
    if args.strict and not rep["pass"]:
        return 1
    return 0 if rep["pass"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
