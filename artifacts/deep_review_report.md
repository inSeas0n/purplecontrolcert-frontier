# Pass-2 Blind Deep Review Report: `PurpleControlCert v1.0.0` (`purplecontrolcert-frontier`)

## Verdict: **PASS** (**0 Blockers**)

All Pass-1 blockers (**Blocker 1** and **Blocker 2**) and targeted observations (**Obs 1, 2, 3, and 6**) were independently re-verified directly on disk and via read-only execution. No soundness, Palomar-pinning, parity, mutant, TCB, or hygiene blockers remain.

---

## Independent Verification of Pass-2 Remediations

### 1. Blocker 1 — Resolved (`lean/Challenge.lean:377-467`, `comparator.json`, `comparator/purplecontrolcert.json`)
- Replaced inferred-type `example := @purple_control_five_pillar_crown` with an explicit full-type anonymous `example` (`lean/Challenge.lean:377-460`) declaring `(sys : PurpleControlSystem)`, all `31` hypotheses (`hP1_game`..`hP5_owasp`), and the complete unfolded 5-pillar conjunction return type inline.
- Automated parse across all `51/51` `example` declarations in `lean/Challenge.lean` confirms **`0` missing explicit top-level `: <Type> :=` annotations**.
- `lean/Challenge.lean:466-467` pins `example : ∃ sys : PurpleControlSystem, PurpleControlCrownConclusion sys := purple_control_crown_inhabited`, and lines `377-460` unify `PurpleControlCrownConclusion sys` definitionally with the explicit inline 5-pillar conjunction.
- Standalone strict Lean check (`lake env lean -D warningAsError=true -D warn.sorry=true Challenge.lean`) exited `0` with empty stderr; `51` `#guard_msgs` pins (`8 []`, `43 [propext]`).
- `comparator.json` and `comparator/purplecontrolcert.json` are byte-identical, match `lean/Challenge.lean`'s `51` theorems 1:1 in order, and all `37/37` `file_sha256` digests match live LF-normalized files on disk (`0` mismatches).

### 2. Blocker 2 — Resolved (`lean/PurpleControlCert/Proofs/Compositional.lean:58-105, 225-240`, `lean/VerifyAxioms.lean`)
- Extracted `PurpleControlCrownConclusion` (`Compositional.lean:58-105`) as the full 5-pillar conjunction covering `P1`–`P5` (laws `P5`–`P18`).
- `purple_control_crown_inhabited : ∃ sys : PurpleControlSystem, PurpleControlCrownConclusion sys` (`Compositional.lean:225-240`) now directly invokes `purple_control_five_pillar_crown purpleControlCrownWitness`, constructively discharging **all `31/31` hypotheses** (`6` P1 + `8` P2 + `5` P3 + `6` P4 + `6` P5) in Lean.
- Standalone strict check (`lake env lean -D warningAsError=true -D warn.sorry=true VerifyAxioms.lean`) exited `0` with empty stderr, auditing all `113/113` project public theorems (`18 []`, `95 [propext]`, `0` missing, `0` extra, `0` forbidden axioms: `0 Classical.choice`, `0 Quot.sound`, `0 sorryAx`, `0 native_decide`).

### 3. Pass-1 Observations 1, 2, 3, and 6 — Resolved
- **Obs 1 (`python/purple_control_ref.py:422-423`):** `evaluate_golden_vector` now validates `params["controls_mask"]` and `params["required_mask"]` directly through `_require_mask24(...)` rather than `int(...)`; direct invocation confirms boolean `controls_mask=True` raises `ValueError`.
- **Obs 2 (`scripts/run_mutant_reintro.py:5`):** Module docstring corrected to `scripts/run_py_witness.py --case M0k`.
- **Obs 3 (`scripts/trust_audit.py:298-304, 598`):** `scan_python_ast_violations` now flags bare `ast.Name` loads of `PY_FORBIDDEN_BUILTINS` (`eval`, `exec`, `__import__`, `compile`), catching `fn = eval; fn("1+1")`, and hard-negative self-test #17 (`reject_py_bare_eval_alias`) passes (`17/17`).
- **Obs 6 & Bibliography/Doc Sync (`docs/REPORT.md`, `docs/TRUSTED_BASE.md`, `README.md`, `llms.txt`, `formalization.yaml`, `CITATION.cff`, `codemeta.json`, `.zenodo.json`, `assets/hero-{dark,light}.svg`):**
  - `docs/REPORT.md:24-26` explicitly states the summed project-owned (`5,689` LOC) and full-repo (`11,415` LOC including `5,726` vendored canon) totals; Section 1 (`docs/REPORT.md:14`) and Section 3.6 (`docs/REPORT.md:64`) are framed accurately; References 1–2 (`docs/REPORT.md:111-112`) cite `USENIX Security Symposium` (pp. 1467–1486, 2026) and `International Conference on Machine Learning` (pp. 16295–16336, 2024).
  - Zero stale Pass-1 TCB counts (`5,601`, `11,327`, `1.6783%`, `0.8299%`, `2,187`, `2,661`) appear anywhere in docs, metadata, SVGs, or tracked artifacts.
  - Size budgets verified: `README.md` = `7,801 B <= 8,192 B`; `llms.txt` = `2,430 B <= 2,560 B`.

---

## Independent Dual-TCB Math & Live Read-Only Verification

- **Dual-TCB Exact Parity (`trust_audit.py` == `artifacts/trust_boundary_report.json` == `artifacts/rc_trust_boundary_receipt.json`):**
  - 4-strata project-owned (`42` files): `94` (Tier-1 `SecuritySpec.lean`) + `659` (Tier-2 models) + `2,268` (disjoint Lean proofs) + `2,668` (safe host Python) = **`5,689` LOC** -> Tier-1 = `94 / 5,689 =` **`1.6523%`** (`<= 5.00%`, `anti_goodhart_vendor_excluded = true`).
  - 5-strata full-repo (`43` files): `5,689 + 5,726` (vendored `ConstellationCoreSingle.lean`) = **`11,415` LOC** (`8,747` Lean + `2,668` Python; full-repo Tier-1 = `94 / 11,415 =` **`0.8235%`**), exact **`0`-LOC delta** vs `artifacts/rc_trust_boundary_receipt.json` (`total_loc = 11,415`, `machine_verified_loc = 8,747`, `safe_host_loc = 2,668`, `beta_audit = 0.0`).
- **Live Read-Only Suite Results (`0 B` GPU):**
  - `lake env lean -D warningAsError=true -D warn.sorry=true VerifyAxioms.lean`: `rc = 0` (`113` audited: `18 []`, `95 [propext]`).
  - `lake env lean -D warningAsError=true -D warn.sorry=true Challenge.lean`: `rc = 0` (`51` explicit `example`s, `51` pins: `8 []`, `43 [propext]`).
  - `python -B python/verify_parity.py --no-write --strict`: `ok = true`, `160/160`, `pearson_r = 1.0`, `max_abs_drift = 0.0`.
  - `python -B python/channel1_purple_audit.py --ci-fixture --strict`: `passed = true`, `pre_post_sha256_equal = true`, `ro_write_rejected = true`.
  - `python -B scripts/run_mutant_reintro.py --pretty`: `ok = true`, `5/5 PASS_BUG_CAUGHT`, `live_repo_unchanged = true`; `--self-test`: `ok = true` (`FAIL_SILENT_PASS_MIRAGE`, `FAIL_PATCH_APPLY`, `FAIL_SYNTAX_OR_IMPORT_ERROR`).
  - `python -B scripts/trust_audit.py --self-test --pretty`: `ok = true`, `17/17` passed.
  - `ruff check --no-cache python/ scripts/ tests/`: `rc = 0`; `ty check python/ scripts/`: `rc = 0`; `pytest tests/ -v -p no:cacheprovider`: `12/12` passed (`rc = 0`).
  - Tracked hygiene scan: `0` CRLF files, `0` BOM files, `0` host-path or username leaks, `0` `ESC-01..ESC-10` findings (`artifacts/rc_purple_escape_audit_receipt.json`).

---

## Remaining Non-Blocking Observations (Minor / Cosmetic)

1. **`scripts/verify_all.py:365` & `tests/test_purplecontrolcert.py:276`:** An inline comment and test function name retain `16` after the 17th self-test was added (the test assertion itself checks `total_cases >= 14` and `passed_cases == total_cases`, passing `17/17`).
2. **`tests/test_purplecontrolcert.py`:** No dedicated unit test specifically calls `evaluate_golden_vector` with a boolean `controls_mask`/`required_mask` (though `_require_mask24` enforces this live in `python/purple_control_ref.py:422-423`, verified directly).
3. **Carry-over modeling notes (non-blocking):** `ViaNegativaSubsumptionSpec` (`lean/PurpleControlCert/Spec/SecuritySpec.lean:102-109`) retains the domain guard `RatQ.le (RatQ.ofNat 2) m` and repeats `hdrag` as its second conjunct; `lean/EmitGoldenVectors.lean` emits `10` families (`160` vectors across all `5` pillars), while the remaining `4` Tier-2 law evaluators are exercised via `lean/neg/`, `M05`, unit tests, and Channel-1.
