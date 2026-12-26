import PurpleControlCert

/-!
# PurpleControlCert.VerifyAxioms

Exhaustive axiom audit over all 113 project-owned public theorems.
Enforces strictly `<= {propext}` (`0 Classical.choice`, `0 Quot.sound`,
`0 sorryAx`, `0 Lean.ofReduceBool`, `0 Lean.trustCompiler`).
-/

/-- info: 'PurpleControlCert.BugInjection.bugInjection_five_mutants_all_separated' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.BugInjection.bugInjection_five_mutants_all_separated

/-- info: 'PurpleControlCert.BugInjection.M01.m01_clean_ne_buggy' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.BugInjection.M01.m01_clean_ne_buggy

/-- info: 'PurpleControlCert.BugInjection.M01.m01_buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.BugInjection.M01.m01_buggy_not_safe

/-- info: 'PurpleControlCert.BugInjection.M01.m01_clean_safe_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.BugInjection.M01.m01_clean_safe_universal

/-- info: 'PurpleControlCert.BugInjection.M01.m01_non_vacuous' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.BugInjection.M01.m01_non_vacuous

/-- info: 'PurpleControlCert.BugInjection.M02.m02_clean_ne_buggy' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.BugInjection.M02.m02_clean_ne_buggy

/-- info: 'PurpleControlCert.BugInjection.M02.m02_buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.BugInjection.M02.m02_buggy_not_safe

/-- info: 'PurpleControlCert.BugInjection.M02.m02_clean_safe_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.BugInjection.M02.m02_clean_safe_universal

/-- info: 'PurpleControlCert.BugInjection.M02.m02_non_vacuous' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.BugInjection.M02.m02_non_vacuous

/-- info: 'PurpleControlCert.BugInjection.M03.m03_clean_ne_buggy' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.BugInjection.M03.m03_clean_ne_buggy

/-- info: 'PurpleControlCert.BugInjection.M03.m03_buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.BugInjection.M03.m03_buggy_not_safe

/-- info: 'PurpleControlCert.BugInjection.M03.m03_clean_safe_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.BugInjection.M03.m03_clean_safe_universal

/-- info: 'PurpleControlCert.BugInjection.M03.m03_non_vacuous' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.BugInjection.M03.m03_non_vacuous

/-- info: 'PurpleControlCert.BugInjection.M04.m04_clean_ne_buggy' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.BugInjection.M04.m04_clean_ne_buggy

/-- info: 'PurpleControlCert.BugInjection.M04.m04_buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.BugInjection.M04.m04_buggy_not_safe

/-- info: 'PurpleControlCert.BugInjection.M04.m04_clean_safe_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.BugInjection.M04.m04_clean_safe_universal

/-- info: 'PurpleControlCert.BugInjection.M04.m04_non_vacuous' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.BugInjection.M04.m04_non_vacuous

/-- info: 'PurpleControlCert.BugInjection.M05.m05_clean_ne_buggy' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.BugInjection.M05.m05_clean_ne_buggy

/-- info: 'PurpleControlCert.BugInjection.M05.m05_buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.BugInjection.M05.m05_buggy_not_safe

/-- info: 'PurpleControlCert.BugInjection.M05.m05_clean_safe_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.BugInjection.M05.m05_clean_safe_universal

/-- info: 'PurpleControlCert.BugInjection.M05.m05_non_vacuous' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.BugInjection.M05.m05_non_vacuous

/-- info: 'PurpleControlCert.Core.pcc_int_mul_lt_mul_of_pos_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Core.pcc_int_mul_lt_mul_of_pos_right

/-- info: 'PurpleControlCert.Core.pcc_int_mul_lt_mul_of_pos_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Core.pcc_int_mul_lt_mul_of_pos_left

/-- info: 'PurpleControlCert.Core.pcc_int_add_lt_add_of_lt_of_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Core.pcc_int_add_lt_add_of_lt_of_le

/-- info: 'PurpleControlCert.Core.pcc_int_add_lt_add_of_le_of_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Core.pcc_int_add_lt_add_of_le_of_lt

/-- info: 'PurpleControlCert.Core.pcc_int_sub_pos_of_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Core.pcc_int_sub_pos_of_lt

/-- info: 'PurpleControlCert.Core.pcc_int_lt_of_sub_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Core.pcc_int_lt_of_sub_pos

/-- info: 'PurpleControlCert.Core.pcc_int_sub_nonneg_of_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Core.pcc_int_sub_nonneg_of_le

/-- info: 'PurpleControlCert.Core.pcc_int_le_of_sub_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Core.pcc_int_le_of_sub_nonneg

/-- info: 'PurpleControlCert.Core.pcc_rat_lt_trans' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Core.pcc_rat_lt_trans

/-- info: 'PurpleControlCert.Core.pcc_rat_lt_of_eqv_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Core.pcc_rat_lt_of_eqv_left

/-- info: 'PurpleControlCert.Core.pcc_rat_lt_of_eqv_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Core.pcc_rat_lt_of_eqv_right

/-- info: 'PurpleControlCert.Core.pcc_rat_zero_lt_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Core.pcc_rat_zero_lt_iff

/-- info: 'PurpleControlCert.Core.pcc_rat_add_lt_add_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Core.pcc_rat_add_lt_add_right

/-- info: 'PurpleControlCert.Core.pcc_rat_add_lt_add_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Core.pcc_rat_add_lt_add_left

/-- info: 'PurpleControlCert.Core.pcc_rat_add_lt_add_of_lt_of_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Core.pcc_rat_add_lt_add_of_lt_of_le

/-- info: 'PurpleControlCert.Core.pcc_rat_add_lt_add_of_le_of_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Core.pcc_rat_add_lt_add_of_le_of_lt

/-- info: 'PurpleControlCert.Core.pcc_rat_mul_lt_mul_of_pos_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Core.pcc_rat_mul_lt_mul_of_pos_right

/-- info: 'PurpleControlCert.Core.pcc_rat_mul_lt_mul_of_pos_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Core.pcc_rat_mul_lt_mul_of_pos_left

/-- info: 'PurpleControlCert.Core.pcc_rat_sub_pos_of_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Core.pcc_rat_sub_pos_of_lt

/-- info: 'PurpleControlCert.Core.pcc_rat_lt_of_sub_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Core.pcc_rat_lt_of_sub_pos

/-- info: 'PurpleControlCert.Core.pcc_rat_sub_nonneg_of_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Core.pcc_rat_sub_nonneg_of_le

/-- info: 'PurpleControlCert.Core.pcc_rat_le_of_sub_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Core.pcc_rat_le_of_sub_nonneg

/-- info: 'PurpleControlCert.Core.pcc_rat_sub_lt_zero_of_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Core.pcc_rat_sub_lt_zero_of_lt

/-- info: 'PurpleControlCert.Core.pcc_rat_lt_divPos_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Core.pcc_rat_lt_divPos_iff

/-- info: 'PurpleControlCert.Core.pcc_rat_divPos_lt_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Core.pcc_rat_divPos_lt_iff

/-- info: 'PurpleControlCert.Core.pcc_rat_divPos_lt_divPos_of_den_gt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Core.pcc_rat_divPos_lt_divPos_of_den_gt

/-- info: 'PurpleControlCert.Core.pcc_rat_divPos_one_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Core.pcc_rat_divPos_one_eqv

/-- info: 'PurpleControlCert.Core.pcc_rat_divPos_self_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Core.pcc_rat_divPos_self_eqv

/-- info: 'PurpleControlCert.Core.pcc_rat_add_sub_cancel_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Core.pcc_rat_add_sub_cancel_eqv

/-- info: 'PurpleControlCert.Core.pcc_rat_sub_lt_sub_of_lt_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Core.pcc_rat_sub_lt_sub_of_lt_right

/-- info: 'PurpleControlCert.Core.pcc_rat_add_pos_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Core.pcc_rat_add_pos_pos

/-- info: 'PurpleControlCert.Core.pcc_rat_add_pos_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Core.pcc_rat_add_pos_nonneg

/-- info: 'PurpleControlCert.Core.pcc_rat_add_nonneg_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Core.pcc_rat_add_nonneg_nonneg

/-- info: 'PurpleControlCert.Core.pcc_ratListProd_nil' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Core.pcc_ratListProd_nil

/-- info: 'PurpleControlCert.Core.pcc_ratListProd_cons' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Core.pcc_ratListProd_cons

/-- info: 'PurpleControlCert.Core.pcc_ratListProd_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Core.pcc_ratListProd_pos

/-- info: 'PurpleControlCert.Core.pcc_ratListProd_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Core.pcc_ratListProd_nonneg

/-- info: 'PurpleControlCert.Core.pcc_ratListProd_le_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Core.pcc_ratListProd_le_one

/-- info: 'PurpleControlCert.Core.pcc_ratListProd_lt_one_of_exists' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Core.pcc_ratListProd_lt_one_of_exists

/-- info: 'PurpleControlCert.Core.pcc_ratListProd_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Core.pcc_ratListProd_append

/-- info: 'PurpleControlCert.Core.pccCheckAny_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Core.pccCheckAny_sound

/-- info: 'PurpleControlCert.Core.pccAnyFin_eq_true_iff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Core.pccAnyFin_eq_true_iff

/-- info: 'PurpleControlCert.Core.pccAllFin_eq_true_iff' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Core.pccAllFin_eq_true_iff

/-- info: 'PurpleControlCert.Core.pcc_finSum_lt_of_pointwise_strict' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Core.pcc_finSum_lt_of_pointwise_strict

/-- info: 'PurpleControlCert.Proofs.p2_p9_ville_single_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p2_p9_ville_single_step

/-- info: 'PurpleControlCert.Proofs.p2_eprocess_multistep_ville_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p2_eprocess_multistep_ville_bound

/-- info: 'PurpleControlCert.Proofs.p2_evalVilleTrajectory_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p2_evalVilleTrajectory_sound

/-- info: 'PurpleControlCert.Proofs.p2_eprocess_supermartingale_le_init' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p2_eprocess_supermartingale_le_init

/-- info: 'PurpleControlCert.Proofs.p2_ppvDen_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p2_ppvDen_pos

/-- info: 'PurpleControlCert.Proofs.p2_p10_two_sided_tnr_ppv_lift' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p2_p10_two_sided_tnr_ppv_lift

/-- info: 'PurpleControlCert.Proofs.p2_p16_exact_oracle_purity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p2_p16_exact_oracle_purity

/-- info: 'PurpleControlCert.Proofs.p2_confusion_inhabited' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p2_confusion_inhabited

/-- info: 'PurpleControlCert.Proofs.p2_eprocess_trajectory_inhabited' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p2_eprocess_trajectory_inhabited

/-- info: 'PurpleControlCert.Proofs.purple_control_five_pillar_crown' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.purple_control_five_pillar_crown

/-- info: 'PurpleControlCert.Proofs.purple_control_crown_inhabited' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.purple_control_crown_inhabited

/-- info: 'PurpleControlCert.Proofs.p3_maskLe24Bool_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p3_maskLe24Bool_iff

/-- info: 'PurpleControlCert.Proofs.p3_ctcm24_galois_adjunction' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p3_ctcm24_galois_adjunction

/-- info: 'PurpleControlCert.Proofs.p3_ctcm24_alpha_mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p3_ctcm24_alpha_mono

/-- info: 'PurpleControlCert.Proofs.p3_ctcm24_gamma_mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p3_ctcm24_gamma_mono

/-- info: 'PurpleControlCert.Proofs.p3_ctcm24_unit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p3_ctcm24_unit

/-- info: 'PurpleControlCert.Proofs.p3_ctcm24_counit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p3_ctcm24_counit

/-- info: 'PurpleControlCert.Proofs.p3_ctcm24_gamma_alpha_gamma_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p3_ctcm24_gamma_alpha_gamma_eq

/-- info: 'PurpleControlCert.Proofs.p3_ctcm24_alpha_gamma_alpha_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p3_ctcm24_alpha_gamma_alpha_eq

/-- info: 'PurpleControlCert.Proofs.p3_ctcm24_surface_conservation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p3_ctcm24_surface_conservation

/-- info: 'PurpleControlCert.Proofs.p3_ctcm24_residual_contraction' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p3_ctcm24_residual_contraction

/-- info: 'PurpleControlCert.Proofs.p3_galois_threat_closure_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p3_galois_threat_closure_spec

/-- info: 'PurpleControlCert.Proofs.p3_p11_galois_residual_contraction' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p3_p11_galois_residual_contraction

/-- info: 'PurpleControlCert.Proofs.p3_ctcm24_inhabited' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p3_ctcm24_inhabited

/-- info: 'PurpleControlCert.Proofs.p4_p12_autoimmune_fpr_equilibrium' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p4_p12_autoimmune_fpr_equilibrium

/-- info: 'PurpleControlCert.Proofs.p4_evalImmuneCalibration_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p4_evalImmuneCalibration_sound

/-- info: 'PurpleControlCert.Proofs.p4_p5_via_negativa_subsumption' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p4_p5_via_negativa_subsumption

/-- info: 'PurpleControlCert.Proofs.p4_p6_expand_contract_advisory' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p4_p6_expand_contract_advisory

/-- info: 'PurpleControlCert.Proofs.p4_immune_inhabited' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p4_immune_inhabited

/-- info: 'PurpleControlCert.Proofs.p5_p13_rsi_covert_sabotage_probe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p5_p13_rsi_covert_sabotage_probe

/-- info: 'PurpleControlCert.Proofs.p5_kEffDen_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p5_kEffDen_pos

/-- info: 'PurpleControlCert.Proofs.p5_p14_cross_family_decorrelation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p5_p14_cross_family_decorrelation

/-- info: 'PurpleControlCert.Proofs.p5_p14_same_family_rho_one_collapse' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p5_p14_same_family_rho_one_collapse

/-- info: 'PurpleControlCert.Proofs.p5_p15_multilayer_owasp_gateway' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p5_p15_multilayer_owasp_gateway

/-- info: 'PurpleControlCert.Proofs.p5_p15_four_layer_owasp_specialization' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p5_p15_four_layer_owasp_specialization

/-- info: 'PurpleControlCert.Proofs.p5_evalOwaspGatewayStack_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p5_evalOwaspGatewayStack_sound

/-- info: 'PurpleControlCert.Proofs.p5_rsi_control_inhabited' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p5_rsi_control_inhabited

/-- info: 'PurpleControlCert.Proofs.p5_owasp_4layer_inhabited' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p5_owasp_4layer_inhabited

/-- info: 'PurpleControlCert.Proofs.p1_p7_stackelberg_immunization' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p1_p7_stackelberg_immunization

/-- info: 'PurpleControlCert.Proofs.p1_evalStackelbergAdmit_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p1_evalStackelbergAdmit_sound

/-- info: 'PurpleControlCert.Proofs.p1_evalStackelbergBatch_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p1_evalStackelbergBatch_sound

/-- info: 'PurpleControlCert.Proofs.p1_p8_adaptive_pssu_dominance' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p1_p8_adaptive_pssu_dominance

/-- info: 'PurpleControlCert.Proofs.p1_p17_fleet_af7_breakeven' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p1_p17_fleet_af7_breakeven

/-- info: 'PurpleControlCert.Proofs.p1_evalFleetBreakeven_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p1_evalFleetBreakeven_sound

/-- info: 'PurpleControlCert.Proofs.p1_p18_mtti_exposure_contraction' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p1_p18_mtti_exposure_contraction

/-- info: 'PurpleControlCert.Proofs.p1_stackelberg_inhabited' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p1_stackelberg_inhabited

/-- info: 'PurpleControlCert.purplecontrolcert_wire_json_lf_hygiene' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.purplecontrolcert_wire_json_lf_hygiene

/-- info: 'PurpleControlCert.purplecontrolcert_golden_rows_lf_hygiene' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.purplecontrolcert_golden_rows_lf_hygiene
