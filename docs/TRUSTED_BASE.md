# Trusted Computing Base & Anti-Goodhart Dual-TCB Audit (`PurpleControlCert v1.0.0`)

This document specifies the exact machine-verified vs. human-audited trust boundary of `purplecontrolcert-frontier`, locked programmatically in `artifacts/trust_boundary_report.json` and reconciled line-for-line against `rc trust-audit boundary`.

## 1. Anti-Goodhart Dual-TCB Accounting (`0`-LOC Delta vs. `rc`)

To prevent diluting Tier-1 specification ratios with vendored shared libraries, `scripts/trust_audit.py` strictly excludes `lean/Vendor/ConstellationCoreSingle.lean` (`5,726` code LOC, `ConstellationCore v2.0.0`, SHA-256 `70b26e3c3f774b0b06b71ea53a3c6af8cd9599fa52db77fc4a46f228d2df3044`) from both the numerator and denominator of the `<= 5.00%` project-owned Tier-1 budget (`anti_goodhart_vendor_excluded = true`).

### Four-Strata Project-Owned Partition (`42` Files)

| Stratum | Scope | Files | Code LOC | Share of Project LOC |
| :--- | :--- | :---: | :---: | :---: |
| **Stratum 1: Tier-1 SecuritySpec** | `lean/PurpleControlCert/Spec/SecuritySpec.lean` | `1` | **`94`** | **`1.6523%`** (`<= 5.00%`) |
| **Stratum 2: Tier-2 Models** | `Core.lean` + 5 pillar `Spec/*.lean` modules | `6` | `659` | `11.5838%` |
| **Stratum 3: Disjoint Lean Proofs** | `Proofs/*.lean`, `BugInjection/**/*.lean`, `Challenge.lean`, `VerifyAxioms.lean`, `EmitGoldenVectors.lean`, `PurpleControlCert.lean` | `26` | `2,268` | `39.8664%` |
| **Stratum 4: Safe Host Python** | `python/*.py`, `scripts/*.py`, `tests/*.py` (zero external runtime deps) | `9` | `2,668` | `46.8975%` |
| **Project-Owned Total (4-Strata)** | **Excluding vendored `ConstellationCoreSingle.lean` & `lean/neg/`** | **`42`** | **`5,689`** | **`100.0000%`** |

### Five-Strata Full-Repository Partition (`43` Files) & `rc` Reconciliation

| Stratum / Auditor | Lean Code LOC | Python Code LOC | Total Code LOC | Tier-1 / `beta_audit` |
| :--- | :---: | :---: | :---: | :---: |
| **Stratum 1–4 (Project-Owned, `42` files)** | `3,021` | `2,668` | `5,689` | `1.6523%` (project Tier-1) |
| **Stratum 5 (Vendored `ConstellationCore v2.0.0`, `1` file)** | `5,726` | `0` | `5,726` | Excluded from Tier-1 gate |
| **5-Strata Full-Repo Total (`43` files)** | **`8,747`** | **`2,668`** | **`11,415`** | **`0.8235%`** (full-repo Tier-1) |
| **`rc trust-audit boundary . --exclude-dir third_party --exclude-dir neg`** | **`8,747`** | **`2,668`** | **`11,415`** | **`0.0000%`** (`0` unverified holes) |
| **Exact Delta (`trust_audit.py` − `rc`)** | **`0` LOC** | **`0` LOC** | **`0` LOC** | Exact parity (`0` holes, `0` sorry) |

## 2. Transitive Tier-1 Import Closure & Zero Orphaned Predicates

- **Transitive Closure (`94` LOC = `1.6523%`):** `lean/PurpleControlCert/Spec/SecuritySpec.lean` imports strictly `Vendor.ConstellationCoreSingle` (`0` project-owned Tier-2 imports). Consequently, the transitive project-owned Tier-1 import closure equals Stratum 1 (`94` LOC) identically.
- **Zero Orphaned Predicates (`ESC-01` Immune):** All `15` top-level `def` declarations in `SecuritySpec.lean` (`ratListProd` and `14` law specifications covering `P5`–`P18`) are proved in `Proofs/` and pinned in `Challenge.lean` and `VerifyAxioms.lean`.

## 3. Per-File Tier-2 Model Breakdown (`artifacts/trust_boundary_report.json`)

| Tier-2 Model Module | Code LOC | Role |
| :--- | :---: | :--- |
| `lean/PurpleControlCert/Core.lean` | `452` | Constructive `RatQ` strict-order algebra, `ratListProd`, `pccAnyFin`/`pccAllFin`, strict `FinSum` |
| `lean/PurpleControlCert/Spec/StackelbergAdaptive.lean` | `46` | Pillar `P1` structs & evaluators (`P7`, `P8`, `P17`, `P18`, `CertComb.checkAll`) |
| `lean/PurpleControlCert/Spec/AnytimeCalibration.lean` | `45` | Pillar `P2` multi-step `EProcessTrajectory`, `ConfusionProfile`, `OraclePurityConfig` |
| `lean/PurpleControlCert/Spec/ImmuneEquilibrium.lean` | `41` | Pillar `P4` `ImmuneProfile`, `ViaNegativaPlan`, `ExpandContractGate` |
| `lean/PurpleControlCert/Spec/GaloisCoverage.lean` | `39` | Pillar `P3` `24`-threat `CTCM-v2` Galois lattice (`galoisAlpha24`/`galoisGamma24`, `FinSum`) |
| `lean/PurpleControlCert/Spec/RsiControlDecorrelation.lean` | `36` | Pillar `P5` `RsiControlConfig`, `CrossFamilyEnsemble`, `OwaspGatewayStack` |
| **Total Tier-2 Model LOC** | **`659`** | `11.5838%` of project-owned LOC |

## 4. Scanner Hardening (`ESC-02`, `ESC-10`) & `17/17` Hard-Negative Self-Tests

`scripts/trust_audit.py` enforces zero-exemption static auditing across all `43` files:
- **Python AST Scanner (`ast.parse` + `ast.walk`):** Tracks module/symbol aliases (`import builtins as b`, `from os import system as f`), flags forbidden imports (`ctypes`, `cffi`, `marshal`), direct/bare/aliased builtin references and calls (`eval`, `exec`, `__import__`, `compile`, including `fn = eval`), attribute references (including indirect `fn = os.system`), dynamic `getattr(mod, forbidden_attr)`, and any non-literal-`False` `subprocess.*(..., shell=...)`.
- **Lean Interpolation-Preserving Lexer:** Strips `--` / `/- ... -/` comments, plain strings, char literals (ignoring primed identifiers like `s'`), raw strings `r#"..."#` (immune to `r#"\"#` backslash confusion), and single/double-backtick quoted Name literals (`` ``sorryAx `` = `0` FPs) while preserving executable expressions inside `s!"{...}"` and `m!"{...}"` (tracking inner string literals inside braces).
- **Verified `17/17` Self-Tests:** `python -B scripts/trust_audit.py --self-test --pretty` verifies `anti_goodhart_vendor_excluded`, `8` Lean lexer cases, and `8` Python AST evasion cases.

## 5. Modeling Boundaries & Explicit Assumptions

1. **Exact Rational vs. Floating-Point Telemetry:** All Lean proofs and `python/purple_control_ref.py` execute in exact rational arithmetic (`RatQ` / `fractions.Fraction`) with zero rounding drift. In `python/channel1_purple_audit.py`, floating-point confusion rates read from live JSON/SQLite telemetry are quantized explicitly to exact millesimal rationals (`round(v * 1000) / 1000`) before certified evaluation.
2. **Finite Lattice Cardinality:** Pillar `P3` models the exact `24`-threat `CTCM-v2` surface lattice (`Fin 24 -> Bool`). Arbitrary larger threat lattices follow the same pointwise Galois adjunction proof pattern when parameterized by `n`.
3. **Independent Multi-Kernel Replay:** Soundness of the Lean kernel is cross-checked by replaying all `51` `Challenge.lean` theorems through `5` independent implementations (`con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`) with axioms strictly bounded by `{propext}`.
4. **Defensive-Only Local Scope:** Mutants `M01`–`M05` execute solely on disposable `TemporaryDirectory()` copies (`live_repo_unchanged == true`), and Channel-1 snapshots never mutate host state (`pre_post_sha256_equal == true`, `?mode=ro&immutable=1`).
