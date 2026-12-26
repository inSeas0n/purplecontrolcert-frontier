<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="PurpleControlCert v1.0.0: Pure-Init Lean 4.37.0 Verification of Closed-Loop Adaptive Purple Control (P5-P18)" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal Verification & Silicon](https://jordanendres.com/systems) · Related: [`constellation-core`](https://doi.org/10.5281/zenodo.25448872) · [`statcert-frontier`](https://doi.org/10.5281/zenodo.25323449) · [Agent Index](llms.txt) · [Technical Report](docs/REPORT.md) · [Trusted Base](docs/TRUSTED_BASE.md)
<!-- fleet:constellation:end -->

# PurpleControlCert: Pure-`Init` Lean `4.37.0` Certification of Closed-Loop Adaptive Purple Control (`P5`–`P18`)

[![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0%20Pure--Init-1A73E8)](lean/lean-toolchain)
[![Palomar 5/5](https://img.shields.io/badge/Palomar-5%2F5%20Kernels-0D7A44)](comparator.json)
[![Golden Parity](https://img.shields.io/badge/Golden%20Vectors-160%2F160%20%28r%3D1.0%29-7C3AED)](artifacts/parity_receipt.json)
[![Mutants](https://img.shields.io/badge/Isolated%20Mutants-5%2F5%20Caught-EA4335)](artifacts/cve_reintro_spec.json)
[![Dual TCB](https://img.shields.io/badge/Tier--1%20Dual%20TCB-1.6523%25-C5221F)](docs/TRUSTED_BASE.md)
[![License](https://img.shields.io/badge/License-MIT%20%7C%20CC0%20%7C%20CC--BY--4.0-465366)](LICENSE)

Pure-`Init` Lean `4.37.0` (`0` Mathlib, `0 sorry`, `0 native_decide`, `0 Classical.choice`, `0 Quot.sound`, axioms strictly $`\subseteq \{\mathrm{propext}\}`$) formal verification and zero-dep Python exact-rational engine certifying all `14` quantitative adaptive-security and AI-control laws (`P5`–`P18`) across five pillars plus `purple_control_five_pillar_crown`.

Consumes verbatim vendored **`ConstellationCore v2.0.0`** (`RatQ`, `FinSum`, `CertComb`, `WireJson`; `43` refs, `0` duplicates, `PIN_VERIFIED`), proves multi-step `List RatQ` e-processes, the `24`-threat `CTCM-v2` Galois lattice, arbitrary $`m`$-layer OWASP gateways, `5/5` isolated mutants (`M01`–`M05`), and `160/160` golden-vector parity (`r = 1.0`, `0.0` drift).

## Key Verified Results

| Gate | Measured Result | Artifact |
| :--- | :--- | :--- |
| **Lean `4.37.0` Tower (`lean/`)** | **110 / 110** Lake jobs (`34` positive modules: `33` project + `1` canon), **113** project public theorems (`18 []`, `95 [propext]`) + **438** canon = **551** total | [`VerifyAxioms.lean`](lean/VerifyAxioms.lean) |
| **Palomar `Challenge.lean` 5-Kernel** | **5 / 5 kernels** (`con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`), **51** `example`s, **51** pins (`8 []`, `43 [propext]`) | [`comparator.json`](comparator.json) |
| **Exact Golden-Vector Parity** | **160 / 160** balanced accept+reject vectors (`10` families × `16`, `160` unique payloads) vs. `python/purple_control_ref.py` (`r = 1.0`, `0.0` drift) | [`parity_receipt.json`](artifacts/parity_receipt.json) |
| **Isolated Mutants & Negatives** | **5 / 5** `BugInjection/Mutants/M01..M05` (`PASS_BUG_CAUGHT`, `live_repo_unchanged = true`); **12 / 12** lowercase `lean/neg/` refutations (`rc = 1`, `0 sorry`) | [`cve_reintro_spec.json`](artifacts/cve_reintro_spec.json) |
| **Snapshot Channel-1 Audit** | Immutable RO (`?mode=ro&immutable=1`) snapshot (`pre_post_sha256_equal = true`, `0` host mutations, `0 B` GPU, `--ci-fixture` offline CI) | [`channel1_purple_audit.json`](artifacts/channel1_purple_audit.json) |
| **Anti-Goodhart Dual TCB & `ESC-01..10`** | **Tier-1:** `94` LOC (**`1.6523%`** `<= 5.00%` of `5,689` project LOC, `0` orphaned) · **Full:** `11,415` (`0.8235%`, `0`-LOC delta vs `rc`); **17 / 17** self-tests; **`0`** `ESC-01..10` | [`TRUSTED_BASE.md`](docs/TRUSTED_BASE.md) |

## Five-Pillar Formal Tower (`lean/PurpleControlCert/`)

| Pillar | Module | Certified Laws & Extensions | Thms (`[]`/`[propext]`) |
| :---: | :--- | :--- | :---: |
| **Spec** | [`SecuritySpec.lean`](lean/PurpleControlCert/Spec/SecuritySpec.lean) | Tier-1 spec (`94` LOC, `1.6523%`, `0` orphaned, imports canon only): `StackelbergImmunizationSpec`, `VilleAnytimeBoundSpec`, `TwoSidedTnrPpvLiftSpec`, `GaloisThreatClosureSpec`, `ImmuneAutoimmuneCostSpec`, `RsiCovertProbeSpec`, `CrossFamilyDecorrelationSpec`, `MultiLayerOwaspGatewaySpec` + 7 specs | Spec (`0`) |
| **Core** | [`Core.lean`](lean/PurpleControlCert/Core.lean) | Constructive `RatQ` strict-order algebra, `ratListProd`, `pccAnyFin`/`pccAllFin`, strict `FinSum` | `44` (`5`/`39`) |
| **P1** | [`StackelbergAdaptive.lean`](lean/PurpleControlCert/Proofs/StackelbergAdaptive.lean) | **P7, P8, P17, P18:** Stackelberg immunization, PSSU (`2510.09023`), `AF-7`, MTTI, `p1_stackelberg_inhabited` | `8` (`0`/`8`) |
| **P2** | [`AnytimeCalibration.lean`](lean/PurpleControlCert/Proofs/AnytimeCalibration.lean) | **P9, P10, P16:** Multi-step `List RatQ` Ville (`p2_eprocess_multistep_ville_bound`), supermartingale, `TNR` `PPV` lift, oracle purity | `9` (`0`/`9`) |
| **P3** | [`GaloisCoverage.lean`](lean/PurpleControlCert/Proofs/GaloisCoverage.lean) | **P3, P11:** `24`-threat `CTCM-v2` Galois adjunction (`p3_ctcm24_galois_adjunction`), idempotence, `FinSum` contraction | `13` (`0`/`13`) |
| **P4** | [`ImmuneEquilibrium.lean`](lean/PurpleControlCert/Proofs/ImmuneEquilibrium.lean) | **P12, P5, P6:** Autoimmune-FPR equilibrium, Via Negativa (`AF-9`), Expand-Contract (`G7`), `p4_immune_inhabited` | `5` (`0`/`5`) |
| **P5** | [`RsiControlDecorrelation.lean`](lean/PurpleControlCert/Proofs/RsiControlDecorrelation.lean) | **P13, P14, P15:** RSI probe (`2610.27735`), Law-`5D1` `k_eff`, arbitrary $`m`$-layer OWASP gateway induction | `9` (`0`/`9`) |
| **Crown** | [`Compositional.lean`](lean/PurpleControlCert/Proofs/Compositional.lean) | 5-pillar capstone `purple_control_five_pillar_crown` + `purple_control_crown_inhabited` | `2` (`0`/`2`) |
| **Mutants** | [`BugInjection/All.lean`](lean/PurpleControlCert/BugInjection/All.lean) | `M01`–`M05` (`Witness`/`NonVacuity`/`Disproof`), `bugInjection_five_mutants_all_separated`, `WireJson` LF-hygiene (`2 []`) | `23` (`13`/`10`) |

## Quick Local Verification (`0 B` GPU)

```powershell
# Run from the repository root (purplecontrolcert-frontier/)
$env:CUDA_VISIBLE_DEVICES = '-1'; $env:HIPPO_TELEMETRY = '0'; $env:CONNECTOME_DISABLE_LEDGER = '1'; $env:ELAN_NO_UPDATE = '1'; $env:PYTHONUTF8 = '1'; $env:PYTHONDONTWRITEBYTECODE = '1'
Push-Location lean; lake build; Pop-Location
python -B python/verify_parity.py --no-write --strict
python -B python/channel1_purple_audit.py --ci-fixture --strict
python -B scripts/run_mutant_reintro.py --pretty
python -B scripts/trust_audit.py --self-test --pretty
python -B scripts/verify_all.py --strict --skip-lean-build --no-write
uv run --no-project --with pytest pytest tests/ -v -p no:cacheprovider
ruff check --no-cache python/ scripts/ tests/
ty check python/ scripts/
```

## Attribution, Licensing & Non-Affiliation

- **Author:** Jordan D. Endres (`Independent Researcher`, Madison, WI · ORCID [`0009-0007-1081-324X`](https://orcid.org/0009-0007-1081-324X) · [`jordanendres.com`](https://jordanendres.com)) · **AI Assistance:** Gemini 4 Neon (XHigh) (all proofs, mutants, parity checks & 5-kernel replays machine-verified).
- **Licenses:** Code [`MIT`](LICENSE) · Data [`CC0-1.0`](LICENSE-DATA-CC0) · Docs [`CC-BY-4.0`](LICENSE-DOCS-CC-BY-4.0).
- **Disclaimer:** Independent personal research; not affiliated with, endorsed by, or sponsored by the authors of cited works, OWASP Foundation, Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio.
