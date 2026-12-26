#!/usr/bin/env python3
"""Isolated Python mutant witness runner (`M01`..`M05`) with `SYNTAX_OR_IMPORT_ERROR_NOT_WITNESS` guard.

Loads `python/purple_control_ref.py` strictly relative to this script's own parent
directory so execution inside a `TemporaryDirectory()` always tests the patched
copy rather than the live repository.
"""

from __future__ import annotations

import argparse
import importlib
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
PY_DIR = ROOT / "python"
if str(PY_DIR) not in sys.path:
    sys.path.insert(0, str(PY_DIR))


def _load_ref() -> Any:
    try:
        return importlib.import_module("purple_control_ref")
    except (SyntaxError, IndentationError, ImportError, ModuleNotFoundError) as exc:
        msg = str(exc).replace("WITNESS_", "REDACTED_")
        print(f"SYNTAX_OR_IMPORT_ERROR_NOT_WITNESS: {type(exc).__name__}: {msg}", file=sys.stderr)
        raise SystemExit(2) from exc


def run_case(case_id: str) -> int:
    ref = _load_ref()
    mod_file = Path(str(ref.__file__)).resolve()
    if not mod_file.is_relative_to(ROOT.resolve()):
        print("SYNTAX_OR_IMPORT_ERROR_NOT_WITNESS: module origin mismatch", file=sys.stderr)
        return 2

    cid = case_id.upper()
    if cid == "M01":
        if not ref.eval_stackelberg_admit(
            Fraction(9, 10), Fraction(1, 10), Fraction(100, 1), Fraction(10, 1)
        ):
            print("NON_VACUITY_FAILURE: clean valid Stackelberg sample rejected", file=sys.stderr)
            return 2
        if ref.eval_stackelberg_admit(
            Fraction(1, 10), Fraction(9, 10), Fraction(-10, 1), Fraction(1, 1)
        ):
            print(
                "WITNESS_M01_STACKELBERG_BREACH_GUARD: mutated guard admitted negative c_breach",
                file=sys.stderr,
            )
            return 1
        print("CLEAN_VERIFIED M01")
        return 0

    if cid == "M02":
        if not ref.eval_two_sided_tnr_lift(
            Fraction(1, 5), Fraction(9, 10), Fraction(1, 10), Fraction(9, 10)
        ):
            print("NON_VACUITY_FAILURE: clean valid TNR lift rejected", file=sys.stderr)
            return 2
        if ref.eval_two_sided_tnr_lift(
            Fraction(1, 5), Fraction(1, 1), Fraction(0, 1), Fraction(0, 1)
        ):
            print(
                "WITNESS_M02_TNR_ZERO_COLLAPSE: mutated guard admitted TNR=0 collapse",
                file=sys.stderr,
            )
            return 1
        print("CLEAN_VERIFIED M02")
        return 0

    if cid == "M03":
        if not ref.eval_galois_closure_admit(0xFFFFFF, 0xFFFFFF):
            print("NON_VACUITY_FAILURE: clean full 24-threat Galois coverage rejected", file=sys.stderr)
            return 2
        if ref.eval_galois_closure_admit(0x000001, 0xFFFFFF):
            print(
                "WITNESS_M03_GALOIS_CLOSURE_LEAK: mutated guard admitted uncovered CTCM-v2 threats",
                file=sys.stderr,
            )
            return 1
        print("CLEAN_VERIFIED M03")
        return 0

    if cid == "M04":
        if not ref.eval_immune_calibration(
            Fraction(1, 10), Fraction(1, 100), Fraction(1, 20), Fraction(1, 50),
            Fraction(40, 1), Fraction(100, 1), Fraction(1, 50),
        ):
            print("NON_VACUITY_FAILURE: clean 1pct FPR immune profile rejected", file=sys.stderr)
            return 2
        if ref.eval_immune_calibration(
            Fraction(1, 2), Fraction(1, 5), Fraction(1, 10), Fraction(1, 20),
            Fraction(40, 1), Fraction(100, 1), Fraction(1, 50),
        ):
            print(
                "WITNESS_M04_AUTOIMMUNE_FPR_CAP: mutated guard admitted 20pct FPR above 2pct cap",
                file=sys.stderr,
            )
            return 1
        print("CLEAN_VERIFIED M04")
        return 0

    if cid == "M05":
        if not ref.eval_cross_family_decorrelation(
            Fraction(3, 1), Fraction(1, 10), Fraction(9, 10)
        ):
            print("NON_VACUITY_FAILURE: clean cross-family decorrelation rejected", file=sys.stderr)
            return 2
        if ref.eval_cross_family_decorrelation(
            Fraction(4, 1), Fraction(1, 1), Fraction(1, 1)
        ):
            print(
                "WITNESS_M05_SAME_FAMILY_RHO1: mutated guard admitted rho=1 same-family collapse",
                file=sys.stderr,
            )
            return 1
        print("CLEAN_VERIFIED M05")
        return 0

    print(f"UNKNOWN_MUTANT_CASE: {cid}", file=sys.stderr)
    return 2


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run single isolated Python mutant witness M01..M05.")
    parser.add_argument("--case", required=True, choices=["M01", "M02", "M03", "M04", "M05"])
    args = parser.parse_args(argv)
    return run_case(args.case)


if __name__ == "__main__":
    raise SystemExit(main())
