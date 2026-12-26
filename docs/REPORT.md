# PurpleControlCert v1.0.0: Technical Report

**Formal Pure-`Init` Lean `4.37.0` Certification of Stackelberg Adaptive Purple Games, Anytime-Valid Calibration, `24`-Threat `CTCM-v2` Galois Coverage, Biological Immune Equilibrium, and AI Control / RSI Sabotage Decorrelation**

- **Author:** Jordan D. Endres (`Independent Researcher`, Madison, WI · ORCID `0009-0007-1081-324X`)
- **AI Verification Assistance:** Gemini 4 Neon (XHigh) — all Lean `4.37.0` proofs, `12/12` negative controls, `5/5` isolated mutants, `160/160` golden-vector parity checks, and `5/5` independent kernel replays were machine-verified.
- **Canon Pin:** `ConstellationCore v2.0.0` (`f195c7e`, `318,445 B`, LF SHA-256 `70b26e3c3f774b0b06b71ea53a3c6af8cd9599fa52db77fc4a46f228d2df3044`, `43` canon references across `RatQ`, `FinSum`, `CertComb`, `WireJson`, `0` duplicates, `PIN_VERIFIED`).
- **Soundness Envelope:** Pure-`Init` Lean `4.37.0` (`-DwarningAsError=true -Dwarn.sorry=true`), `0` Mathlib, `0 sorryAx`, `0 native_decide`, `0 Classical.choice`, `0 Quot.sound`, axioms strictly $`\subseteq \{\mathrm{propext}\}`$, `0 B` GPU (`size_vram == 0`).

---

## 1. Overview & Motivation

Modern AI security and alignment evaluation suffers from four coupled structural failure modes: (1) static red-teaming suites whose apparent protection (`< 2%` static attack success rate) collapses as adaptive attacks bypass defenses above `90%` when an attacker moves second [1], (2) miscalibrated automated evaluation [4] and Goodhart proxy gaming [5], (3) intentional subversion against AI control protocols [2] and covert sabotage in recursive self-improvement (RSI) pipelines that satisfies main-task metrics while installing misaligned side objectives [3], and (4) ad-hoc regex security gates vulnerable to AST aliasing, interpolated-string smuggling, and per-repository whack-a-mole patching.

`PurpleControlCert` establishes a machine-checked, exact-rational mathematical foundation unifying all `14` quantitative closed-loop Purple Team laws (`P5`–`P18`) across five orthogonal pillars (`P1`–`P5`) and a genuine five-pillar conjunction crown (`purple_control_five_pillar_crown`), paired with a zero-dependency Python exact-rational reference engine (`python/purple_control_ref.py`), `160` balanced accept+reject golden vectors (`r = 1.0`, `max_abs_drift = 0.0`), `5/5` pillar-complete isolated mutants (`M01`–`M05`), `12/12` semantic negative controls, and a snapshot-only Channel-1 Connectome telemetry audit.

---

## 2. Architecture & Transitive Two-Tier Specification

To satisfy an Anti-Goodhart Dual-TCB boundary (`<= 5.0%` project-owned Tier-1 specification LOC excluding vendored proof canon), `PurpleControlCert` separates normative specifications from executable models and proofs:

- **Tier-1 Normative Specification (`lean/PurpleControlCert/Spec/SecuritySpec.lean`, `94` LOC, `1.6523%`):** Imports strictly `Vendor.ConstellationCoreSingle` (`0` project-owned Tier-2 imports, so transitive project-owned Tier-1 closure equals `94` LOC exactly). Every single one of its `15` declarations (`ratListProd` plus `14` law specifications) is proved in `Proofs/` and pinned in `lean/Challenge.lean` and `lean/VerifyAxioms.lean` (`0` orphaned Tier-1 predicates, `ESC-01` clean).
- **Tier-2 Models (`659` LOC across `6` files):** `Core.lean` (`452` LOC) plus five pillar model files defining `StackelbergGame`, `EProcessTrajectory`, `ConfusionProfile`, `galoisAlpha24`/`galoisGamma24`, `ImmuneProfile`, `RsiControlConfig`, `OwaspGatewayStack`, and decidable exact-rational evaluators.
- **Proofs, Mutants & Harnesses (`2,268` Disjoint Lean LOC + `2,668` Safe Host Python LOC = `5,689` Project-Owned LOC; `11,415` Full-Repo LOC including `5,726` Vendored Canon):** `113` audited project-owned public theorems (`18` zero-axiom `[]` and `95` `[propext]`, `0 Classical.choice`, `0 Quot.sound`) re-exported alongside `BugInjection.All` from `lean/PurpleControlCert.lean`.

---

## 3. Five-Pillar Certified Proof Tower & Compositional Crown

### 3.1 Pillar `P1`: Stackelberg Adaptive Immunization, PSSU, Fleet `AF-7` & MTTI (`Proofs/StackelbergAdaptive.lean`)

- **Law `P7` (`p1_p7_stackelberg_immunization` -> `StackelbergImmunizationSpec`):** Whenever breach cost $`c_{\mathrm{breach}} > 0`$, immunization cost $`c_{\mathrm{imm}} > 0`$, and adaptive ASR drop beats the cost ratio $`\mathrm{ASR}_0 - \mathrm{ASR}_1 > c_{\mathrm{imm}} / c_{\mathrm{breach}}`$, root-class immunization strictly cuts both total expected loss $`\mathrm{ASR}_1 c_{\mathrm{breach}} + c_{\mathrm{imm}} < \mathrm{ASR}_0 c_{\mathrm{breach}}`$ and worst-case adaptive ASR $`\mathrm{ASR}_1 < \mathrm{ASR}_0`$. Executable soundness is proved in `p1_evalStackelbergAdmit_sound` and lifted to lists via `ConstellationCore.CertComb.checkAll` in `p1_evalStackelbergBatch_sound`.
- **Law `P8` (`p1_p8_adaptive_pssu_dominance` -> `AdaptivePssuDominanceSpec`):** Grounded in Nasr et al. [1], any positive adaptive uplift $`\Delta_{\mathrm{PSSU}} > 0`$ under loss $`L > 0`$ strictly increases expected breach loss $`p_{\mathrm{stat}} L < (p_{\mathrm{stat}} + \Delta_{\mathrm{PSSU}}) L`$.
- **Law `P17` (`p1_p17_fleet_af7_breakeven` -> `FleetBreakevenSpec`):** Past fleet break-even $`N_{\mathrm{fleet}} > c_{\mathrm{gate}} / (p_{\mathrm{esc}} L_{\mathrm{patch}})`$ (with $`p_{\mathrm{esc}} L_{\mathrm{patch}} > 0`$), shared root-class fleet gating yields strictly positive net savings over reactive patching (`p1_evalFleetBreakeven_sound`).
- **Law `P18` (`p1_p18_mtti_exposure_contraction` -> `MttiExposureSpec`):** For arrival rate $`\lambda > 0`$, strictly shorter MTTI strictly contracts cumulative exposure $`\lambda \cdot \mathrm{MTTI}_{\mathrm{new}} < \lambda \cdot \mathrm{MTTI}_{\mathrm{old}}`$.
- **Non-Vacuity:** Constructive witness `p1_stackelberg_inhabited` instantiates a concrete `StackelbergGame` satisfying `evalStackelbergAdmit` and strict P7 reduction.

### 3.2 Pillar `P2`: Multi-Step Anytime-Valid Calibration & Exact-Oracle Purity (`Proofs/AnytimeCalibration.lean`)

- **Law `P9` (`p2_p9_ville_single_step` -> `VilleAnytimeBoundSpec` & `p2_eprocess_multistep_ville_bound`):** Proves both single-step Ville optional-stopping bounds ($`1 / e_{\mathrm{val}} \le \alpha \land 0 < \alpha`$) and arbitrary-horizon multi-step `List RatQ` e-process trajectories `eProcessValue` via `pcc_ratListProd_pos` (`p2_evalVilleTrajectory_sound`), motivated by anytime-valid adaptive auditing [4]. Supermartingale wealth preservation (`p2_eprocess_supermartingale_le_init`) proves that step factors in $`[0, 1]`$ preserve $`E_T \le E_0`$.
- **Law `P10` (`p2_p10_two_sided_tnr_ppv_lift` -> `TwoSidedTnrPpvLiftSpec`):** Under base rate $`\pi \in (0, 1)`$ and $`\mathrm{TPR} > 0`$, strictly lifting $`\mathrm{TNR}_{\mathrm{bad}} < \mathrm{TNR}_{\mathrm{good}} \le 1`$ strictly increases positive predictive value `PPV`, proving why one-sided `TPR`-only checks fail under Goodhart pressure [5].
- **Law `P16` (`p2_p16_exact_oracle_purity` -> `ExactOraclePuritySpec`):** Any positive surrogate contamination $`\varepsilon > 0`$ with $`\mathrm{gain} + c_{\mathrm{err}} > 0`$ strictly degrades expected utility $`(1 - \varepsilon)\mathrm{gain} - \varepsilon c_{\mathrm{err}} < \mathrm{gain}`$.
- **Non-Vacuity:** Concrete inhabitants `p2_confusion_inhabited` (`ConfusionProfile`) and `p2_eprocess_trajectory_inhabited` (3-step `EProcessTrajectory`).

### 3.3 Pillar `P3`: Exact `24`-Threat `CTCM-v2` Galois Lattice & `FinSum` Contraction (`Proofs/GaloisCoverage.lean`)

- **Exact Finite Galois Connection (`p3_ctcm24_galois_adjunction`):** Over the `24`-threat `CTCM-v2` lattice (`Fin 24 -> Bool`) and arbitrary relation `rel : Fin 24 -> Fin 24 -> Bool` (specialized to canonical `ctcmV2Rel`), proves the exact Galois adjunction $`\alpha(C) \le T \iff C \le \gamma(T)`$ between `galoisAlpha24` and `galoisGamma24`, monotonicity (`p3_ctcm24_alpha_mono`, `p3_ctcm24_gamma_mono`), extensive unit (`p3_ctcm24_unit`), reductive counit (`p3_ctcm24_counit`), and pointwise idempotent closures `p3_ctcm24_gamma_alpha_gamma_eq` and `p3_ctcm24_alpha_gamma_alpha_eq`.
- **`FinSum` Conservation & Residual Contraction (`p3_ctcm24_surface_conservation`, `p3_ctcm24_residual_contraction`, `p3_galois_threat_closure_spec`, `p3_p11_galois_residual_contraction`):** Uses `ConstellationCore.FinSum.finSum 24` to prove exact conservation `coveredSurface24 + residualSurface24 = totalSurface24` and strict non-negative residual surface contraction whenever newly covered threats carry positive weight, plus rational Law `P11`.
- **Non-Vacuity:** Concrete 24-threat witness `p3_ctcm24_inhabited` (`0x00FFFF` -> `0xFFFFFF`).

### 3.4 Pillar `P4`: Biological Immune Equilibrium, Via Negativa & Expand-Contract (`Proofs/ImmuneEquilibrium.lean`)

- **Law `P12` (`p4_p12_autoimmune_fpr_equilibrium` -> `ImmuneAutoimmuneCostSpec`, `p4_evalImmuneCalibration_sound`):** Strictly lowering FPR without increasing escape leak under $`c_{\mathrm{fp}} > 0, c_{\mathrm{fn}} \ge 0`$ strictly cuts total autoimmune + escape cost while enforcing the `2%` FPR cap.
- **Law `P5` (`p4_p5_via_negativa_subsumption` -> `ViaNegativaSubsumptionSpec`):** Replacing $`m \ge 2`$ heuristic checks with a strictly stronger, lower-cost formal invariant strictly reduces both aggregate risk and surface drag.
- **Law `P6` (`p4_p6_expand_contract_advisory` -> `ExpandContractAdvisorySpec`):** When uncalibrated disruption $`\mathrm{FPR}_0 L_{\mathrm{disrupt}}`$ exceeds leak risk $`p_{\mathrm{bug}} L_{\mathrm{leak}}`$, immediate blocking yields strictly negative EV relative to advisory calibration.
- **Non-Vacuity:** Concrete `ImmuneProfile` inhabitant `p4_immune_inhabited`.

### 3.5 Pillar `P5`: RSI Covert-Sabotage Probes, Law-`5D1` Decorrelation & `$m$`-Layer OWASP Gateways (`Proofs/RsiControlDecorrelation.lean`)

- **Law `P13` (`p5_p13_rsi_covert_sabotage_probe` -> `RsiCovertProbeSpec`):** Grounded in AI Control [2] and RSI Control [3], for $`p_{\mathrm{install}} > 0`$, any held-out behavioral probe beating cover-only detection ($`p_{\mathrm{probe}} > p_{\mathrm{cover}}`$) strictly lowers undetected covert sabotage $`p_{\mathrm{install}}(1 - p_{\mathrm{probe}}) < p_{\mathrm{install}}(1 - p_{\mathrm{cover}})`$.
- **Law `P14` (`p5_p14_cross_family_decorrelation` -> `CrossFamilyDecorrelationSpec` & `p5_p14_same_family_rho_one_collapse`):** For $`k \ge 2`$ and $`0 \le \rho_{\mathrm{cross}} < \rho_{\mathrm{same}}`$, cross-family effective verifier count $`k_{\mathrm{eff}} = k / (1 + (k - 1)\rho)`$ strictly dominates same-family ensembles, while $`\rho = 1`$ collapses identically to $`k_{\mathrm{eff}} = 1`$.
- **Law `P15` (`p5_p15_multilayer_owasp_gateway` -> `MultiLayerOwaspGatewaySpec`, `p5_p15_four_layer_owasp_specialization`, `p5_evalOwaspGatewayStack_sound`):** Proves by induction over arbitrary `List RatQ` stacks that any `$m$`-layer gateway with bypass probabilities in $`[0, 1]`$ and at least one layer $`< 1`$ strictly lowers composite bypass $`p_{\mathrm{llm}} \cdot \prod_i p_i < p_{\mathrm{llm}}`$, specializing to the 4-layer OWASP agentic/tool/RAG/whisper stack.
- **Non-Vacuity:** Concrete inhabitants `p5_rsi_control_inhabited` and `p5_owasp_4layer_inhabited`.

### 3.6 Compositional Five-Pillar Crown (`Proofs/Compositional.lean`)

`purple_control_five_pillar_crown` composes all five pillars simultaneously over a unified `PurpleControlSystem` record into a genuine 5-way conjunction (`PurpleControlCrownConclusion`) covering every quantitative guarantee in `P1`–`P5`, discharged non-vacuously by `purple_control_crown_inhabited`, which directly invokes `purple_control_five_pillar_crown` on `purpleControlCrownWitness` across all `31` hypotheses.

---

## 4. Exact Axiom Audit, `5/5` Isolated Mutants & `12/12` Negative Controls

Every project-owned public theorem (`113` total) is audited in `lean/VerifyAxioms.lean` with exact `#guard_msgs` pins (`0 Classical.choice`, `0 Quot.sound`, `0 sorryAx`, `0 Lean.ofReduceBool`, `0 Lean.trustCompiler`):

| Namespace | Zero-Axiom `[]` | `[propext]` Only | Total Public Theorems |
| :--- | :---: | :---: | :---: |
| `PurpleControlCert` (Root `WireJson` LF-hygiene) | `2` | `0` | `2` |
| `PurpleControlCert.BugInjection` (Master separation) | `1` | `0` | `1` |
| `PurpleControlCert.BugInjection.M01`–`M05` (`5 × (2 [] + 2 [propext])`) | `10` | `10` | `20` |
| `PurpleControlCert.Core` (`RatQ` / `ratListProd` / `Fin` / `FinSum`) | `5` | `39` | `44` |
| `PurpleControlCert.Proofs` (`P1`–`P5` + Compositional Crown) | `0` | `46` | `46` |
| **Total Project-Owned Public Theorems** | **`18`** | **`95`** | **`113`** |

`lean/Challenge.lean` restates `51` headline anonymous `example`s and pins `51` `#guard_msgs` axiom checks (`8 []`, `43 [propext]`), replayed across all `5/5` independent Palomar kernels (`con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`).

### Five Pillar-Complete Isolated Mutants (`M01`–`M05`)

| Mutant | Pillar | Injected Defect (`patches/m0k_*.diff`) | Lean Disproof (`[]`) | Witness Token (`TemporaryDirectory()`) |
| :---: | :---: | :--- | :--- | :--- |
| **`M01`** | `P1` | Drops `c_breach > 0` guard | `m01_buggy_not_safe` | `WITNESS_M01_STACKELBERG_BREACH_GUARD` |
| **`M02`** | `P2` | Permits `TNR = 0` collapse | `m02_buggy_not_safe` | `WITNESS_M02_TNR_ZERO_COLLAPSE` |
| **`M03`** | `P3` | Drops `CTCM-v2` Galois closure | `m03_buggy_not_safe` | `WITNESS_M03_GALOIS_CLOSURE_LEAK` |
| **`M04`** | `P4` | Relaxes `2%` autoimmune-FPR cap | `m04_buggy_not_safe` | `WITNESS_M04_AUTOIMMUNE_FPR_CAP` |
| **`M05`** | `P5` | Relaxes Law-`5D1` to `rho = 1` | `m05_buggy_not_safe` | `WITNESS_M05_SAME_FAMILY_RHO1` |

All `5/5` mutants return `PASS_BUG_CAUGHT` under both `scripts/run_mutant_reintro.py` and `rc trust-audit cve-reintro` with `live_repo_unchanged == true`, and anti-mirage self-tests confirm fail-closed `FAIL_SILENT_PASS_MIRAGE` on benign no-op patches, `FAIL_PATCH_APPLY` on corrupt diffs, and `FAIL_SYNTAX_OR_IMPORT_ERROR` on syntax-broken patches. All `12/12` lowercase semantic negative controls (`lean/neg/neg_01..12_*.lean`, zero literal `sorry`) genuinely fail with `rc = 1` (`"proved that the proposition ... is false"`).

---

## 5. Exact-Rational Parity & Snapshot Channel-1 Connectome Audit

- **Golden-Vector Parity (`160/160`):** `lean/EmitGoldenVectors.lean` emits `160` balanced accept+reject vectors (`10` families × `16`: `80` accept, `80` reject, `160` unique payloads) using `ConstellationCore.WireJson`. `python/verify_parity.py --no-write --strict` confirms `matched == 160`, `agreement_rate == 1.0`, exact integer `pearson_r == 1.0`, and exact `Fraction` `max_abs_drift == 0.0`.
- **Snapshot-Only Channel-1 Connectome Purple Audit (`artifacts/channel1_purple_audit.json`):** Copies `stream_confusion.json`, `aaeli_state.sqlite`, and `failure_memory.sqlite` (plus `-wal`/`-shm`) into a disposable `TemporaryDirectory()`, opens SQLite strictly via `file:...?mode=ro&immutable=1` (`ro_write_rejected == true`), asserts exact pre/post SHA-256 equality (`pre_post_sha256_equal == true`, `host_mutations == 0`, `0 B` GPU), and certifies live `P10` `PPV` lifts across `3` low-`TNR` domains (out of `10` tracked), `P9` Ville e-threshold (`20/1` at `alpha = 1/20` across `2` sessions / `160` observations / `36` audits), and `failure_memory` diversity (`150` dead ends across `7` categories, normalized entropy `0.633029`, `0` security-escape entries). Offline `--ci-fixture` reproduces the full audit on Ubuntu CI without host stores.

---

## 6. References

1. Milad Nasr, Nicholas Carlini, Chawin Sitawarin, Sander V. Schulhoff, Jamie Hayes, Michael Ilie, Juliette Pluto, Shuang Song, Harsh Chaudhari, Ilia Shumailov, Abhradeep Thakurta, Kai Yuanqing Xiao, Andreas Terzis, and Florian Tramèr, "The Attacker Moves Second: Stronger Adaptive Attacks Bypass Defenses Against LLM Jailbreaks and Prompt Injections," USENIX Security Symposium, pp. 1467–1486 (2026), arXiv:2510.09023.
2. Ryan Greenblatt, Buck Shlegeris, Kshitij Sachan, and Fabien Roger, "AI Control: Improving Safety Despite Intentional Subversion," International Conference on Machine Learning, pp. 16295–16336 (2024), arXiv:2312.06942.
3. Kaiwen Zhou and Udari Madhushani Sehwag, "RSI Control: Can AI Models Perform Covert Sabotage in the Self-Improvement Process?," arXiv:2610.27735 (2026).
4. Hongfu Gao, Jiang Hu, Pengfei Liu, and Wang Zhou, "Anytime-Valid Empirical Likelihood Inference from LLM Annotations with Adaptive Human Auditing," arXiv:2611.15197 (2026).
5. David Manheim and Scott Garrabrant, "Categorizing Variants of Goodhart's Law," arXiv:1803.04585 (2018).
