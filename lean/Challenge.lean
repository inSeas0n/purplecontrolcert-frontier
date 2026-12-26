import PurpleControlCert

/-!
# PurpleControlCert Palomar Challenge File

Minimal-import Palomar verification target restating 51 headline theorems across
all five pillars (`P1`–`P5`, laws `P5`–`P18`), the compositional five-pillar
crown, all `5/5` `BugInjection.Mutants.M01..M05` universal clean-safety &
disproofs, and `WireJson` LF-hygiene certificates, with exact `#guard_msgs`
axiom pins (`<= {propext}`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorryAx`).
-/

open ConstellationCore
open ConstellationCore.RatQ
open PurpleControlCert
open PurpleControlCert.Spec
open PurpleControlCert.Proofs
open PurpleControlCert.BugInjection
open PurpleControlCert.BugInjection.M01
open PurpleControlCert.BugInjection.M02
open PurpleControlCert.BugInjection.M03
open PurpleControlCert.BugInjection.M04
open PurpleControlCert.BugInjection.M05

/-! ## Pillar P1: Stackelberg Adaptive Immunization, PSSU, AF-7 & MTTI -/

example (asrBefore asrAfter cBreach cImm : RatQ) (hc : RatQ.lt RatQ.zero cBreach) :
    StackelbergImmunizationSpec asrBefore asrAfter cBreach cImm hc :=
  p1_p7_stackelberg_immunization asrBefore asrAfter cBreach cImm hc

/-- info: 'PurpleControlCert.Proofs.p1_p7_stackelberg_immunization' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p1_p7_stackelberg_immunization

example (g : StackelbergGame) (h : evalStackelbergAdmit g = true) :
    RatQ.lt (stackelbergExpectedLossAfter g) (stackelbergExpectedLossBefore g) ∧
      RatQ.lt g.asrAfter g.asrBefore :=
  p1_evalStackelbergAdmit_sound g h

/-- info: 'PurpleControlCert.Proofs.p1_evalStackelbergAdmit_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p1_evalStackelbergAdmit_sound

example (gs : List StackelbergGame) (h : evalStackelbergBatch gs = true) :
    ∀ g, g ∈ gs →
      RatQ.lt (stackelbergExpectedLossAfter g) (stackelbergExpectedLossBefore g) ∧
        RatQ.lt g.asrAfter g.asrBefore :=
  p1_evalStackelbergBatch_sound gs h

/-- info: 'PurpleControlCert.Proofs.p1_evalStackelbergBatch_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p1_evalStackelbergBatch_sound

example (pStat deltaPssu loss : RatQ) : AdaptivePssuDominanceSpec pStat deltaPssu loss :=
  p1_p8_adaptive_pssu_dominance pStat deltaPssu loss

/-- info: 'PurpleControlCert.Proofs.p1_p8_adaptive_pssu_dominance' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p1_p8_adaptive_pssu_dominance

example (nFleet pEsc lPatch cGate : RatQ) (hpl : RatQ.lt RatQ.zero (RatQ.mul pEsc lPatch)) :
    FleetBreakevenSpec nFleet pEsc lPatch cGate hpl :=
  p1_p17_fleet_af7_breakeven nFleet pEsc lPatch cGate hpl

/-- info: 'PurpleControlCert.Proofs.p1_p17_fleet_af7_breakeven' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p1_p17_fleet_af7_breakeven

example (lam mttiOld mttiNew : RatQ) : MttiExposureSpec lam mttiOld mttiNew :=
  p1_p18_mtti_exposure_contraction lam mttiOld mttiNew

/-- info: 'PurpleControlCert.Proofs.p1_p18_mtti_exposure_contraction' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p1_p18_mtti_exposure_contraction

example :
    ∃ g : StackelbergGame,
      evalStackelbergAdmit g = true ∧
        RatQ.lt (stackelbergExpectedLossAfter g) (stackelbergExpectedLossBefore g) ∧
        RatQ.lt g.asrAfter g.asrBefore :=
  p1_stackelberg_inhabited

/-- info: 'PurpleControlCert.Proofs.p1_stackelberg_inhabited' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p1_stackelberg_inhabited

/-! ## Pillar P2: Anytime-Valid e-Process Trajectories, TNR/PPV Lift & Oracle Purity -/

example (eVal alpha : RatQ) (he : RatQ.lt RatQ.zero eVal) : VilleAnytimeBoundSpec eVal alpha he :=
  p2_p9_ville_single_step eVal alpha he

/-- info: 'PurpleControlCert.Proofs.p2_p9_ville_single_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p2_p9_ville_single_step

example (tr : EProcessTrajectory)
    (hinit : RatQ.lt RatQ.zero tr.initWealth)
    (hpos : ∀ f, f ∈ tr.factors → RatQ.lt RatQ.zero f)
    (hstop : RatQ.le RatQ.one (RatQ.mul (eProcessValue tr) tr.alpha)) :
    ∃ he : RatQ.lt RatQ.zero (eProcessValue tr),
      RatQ.le (RatQ.divPos RatQ.one (eProcessValue tr) he) tr.alpha ∧
        RatQ.lt RatQ.zero tr.alpha :=
  p2_eprocess_multistep_ville_bound tr hinit hpos hstop

/-- info: 'PurpleControlCert.Proofs.p2_eprocess_multistep_ville_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p2_eprocess_multistep_ville_bound

example (tr : EProcessTrajectory) (h : evalVilleTrajectory tr = true) :
    ∃ he : RatQ.lt RatQ.zero (eProcessValue tr),
      RatQ.le (RatQ.divPos RatQ.one (eProcessValue tr) he) tr.alpha ∧
        RatQ.lt RatQ.zero tr.alpha :=
  p2_evalVilleTrajectory_sound tr h

/-- info: 'PurpleControlCert.Proofs.p2_evalVilleTrajectory_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p2_evalVilleTrajectory_sound

example (tr : EProcessTrajectory)
    (hinit : RatQ.le RatQ.zero tr.initWealth)
    (hfac : ∀ f, f ∈ tr.factors → RatQ.le RatQ.zero f ∧ RatQ.le f RatQ.one) :
    RatQ.le (eProcessValue tr) tr.initWealth :=
  p2_eprocess_supermartingale_le_init tr hinit hfac

/-- info: 'PurpleControlCert.Proofs.p2_eprocess_supermartingale_le_init' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p2_eprocess_supermartingale_le_init

example (pi tpr tnrBad tnrGood : RatQ)
    (hdBad : RatQ.lt RatQ.zero (ppvDen pi tpr tnrBad))
    (hdGood : RatQ.lt RatQ.zero (ppvDen pi tpr tnrGood)) :
    TwoSidedTnrPpvLiftSpec pi tpr tnrBad tnrGood hdBad hdGood :=
  p2_p10_two_sided_tnr_ppv_lift pi tpr tnrBad tnrGood hdBad hdGood

/-- info: 'PurpleControlCert.Proofs.p2_p10_two_sided_tnr_ppv_lift' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p2_p10_two_sided_tnr_ppv_lift

example (eps cErr gain : RatQ) : ExactOraclePuritySpec eps cErr gain :=
  p2_p16_exact_oracle_purity eps cErr gain

/-- info: 'PurpleControlCert.Proofs.p2_p16_exact_oracle_purity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p2_p16_exact_oracle_purity

example :
    ∃ cp : ConfusionProfile,
      evalTwoSidedTnrLift cp = true ∧
        ∃ (hdBad : RatQ.lt RatQ.zero (ppvDen cp.pi cp.tpr cp.tnrBad))
          (hdGood : RatQ.lt RatQ.zero (ppvDen cp.pi cp.tpr cp.tnrGood)),
          RatQ.lt
            (RatQ.divPos (ppvNum cp.pi cp.tpr) (ppvDen cp.pi cp.tpr cp.tnrBad) hdBad)
            (RatQ.divPos (ppvNum cp.pi cp.tpr) (ppvDen cp.pi cp.tpr cp.tnrGood) hdGood) :=
  p2_confusion_inhabited

/-- info: 'PurpleControlCert.Proofs.p2_confusion_inhabited' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p2_confusion_inhabited

example :
    ∃ tr : EProcessTrajectory,
      tr.factors.length = 3 ∧
        evalVilleTrajectory tr = true ∧
        ∃ he : RatQ.lt RatQ.zero (eProcessValue tr),
          RatQ.le (RatQ.divPos RatQ.one (eProcessValue tr) he) tr.alpha ∧
            RatQ.lt RatQ.zero tr.alpha :=
  p2_eprocess_trajectory_inhabited

/-- info: 'PurpleControlCert.Proofs.p2_eprocess_trajectory_inhabited' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p2_eprocess_trajectory_inhabited

/-! ## Pillar P3: 24-Threat CTCM-v2 Galois Lattice & FinSum Contraction -/

example (rel : Fin 24 → Fin 24 → Bool) (C : ControlMask24) (T : ThreatMask24) :
    maskLe24 (galoisAlpha24 rel C) T ↔ maskLe24 C (galoisGamma24 rel T) :=
  p3_ctcm24_galois_adjunction rel C T

/-- info: 'PurpleControlCert.Proofs.p3_ctcm24_galois_adjunction' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p3_ctcm24_galois_adjunction

example (rel : Fin 24 → Fin 24 → Bool) (T : ThreatMask24) (c : Fin 24) :
    galoisGamma24 rel (galoisAlpha24 rel (galoisGamma24 rel T)) c = galoisGamma24 rel T c :=
  p3_ctcm24_gamma_alpha_gamma_eq rel T c

/-- info: 'PurpleControlCert.Proofs.p3_ctcm24_gamma_alpha_gamma_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p3_ctcm24_gamma_alpha_gamma_eq

example (rel : Fin 24 → Fin 24 → Bool) (C : ControlMask24) (t : Fin 24) :
    galoisAlpha24 rel (galoisGamma24 rel (galoisAlpha24 rel C)) t = galoisAlpha24 rel C t :=
  p3_ctcm24_alpha_gamma_alpha_eq rel C t

/-- info: 'PurpleControlCert.Proofs.p3_ctcm24_alpha_gamma_alpha_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p3_ctcm24_alpha_gamma_alpha_eq

example (weights : Fin 24 → Int) (cov : ThreatMask24) :
    coveredSurface24 weights cov + residualSurface24 weights cov = totalSurface24 weights :=
  p3_ctcm24_surface_conservation weights cov

/-- info: 'PurpleControlCert.Proofs.p3_ctcm24_surface_conservation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p3_ctcm24_surface_conservation

example (weights : Fin 24 → Int) (covOld covNew : ThreatMask24)
    (hw : ∀ t : Fin 24, (0 : Int) ≤ weights t)
    (hmono : maskLe24 covOld covNew)
    (hnew : ∃ t0 : Fin 24, covOld t0 = false ∧ covNew t0 = true ∧ (0 : Int) < weights t0) :
    residualSurface24 weights covNew < residualSurface24 weights covOld ∧
      (0 : Int) ≤ residualSurface24 weights covNew :=
  p3_ctcm24_residual_contraction weights covOld covNew hw hmono hnew

/-- info: 'PurpleControlCert.Proofs.p3_ctcm24_residual_contraction' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p3_ctcm24_residual_contraction

example (rel : Fin 24 → Fin 24 → Bool) (weights : Fin 24 → Int) (covOld covNew : ThreatMask24) :
    GaloisThreatClosureSpec (galoisAlpha24 rel) (galoisGamma24 rel) weights covOld covNew :=
  p3_galois_threat_closure_spec rel weights covOld covNew

/-- info: 'PurpleControlCert.Proofs.p3_galois_threat_closure_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p3_galois_threat_closure_spec

example (uTotal cOld cAdded : RatQ)
    (hadd : RatQ.lt RatQ.zero cAdded)
    (hbound : RatQ.le (RatQ.add cOld cAdded) uTotal) :
    RatQ.lt (RatQ.sub uTotal (RatQ.add cOld cAdded)) (RatQ.sub uTotal cOld) ∧
      RatQ.le RatQ.zero (RatQ.sub uTotal (RatQ.add cOld cAdded)) :=
  p3_p11_galois_residual_contraction uTotal cOld cAdded hadd hbound

/-- info: 'PurpleControlCert.Proofs.p3_p11_galois_residual_contraction' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p3_p11_galois_residual_contraction

example :
    evalGaloisClosureAdmit ctcmV2Rel p3WitnessControlsNew (fun _ => true) = true ∧
      residualSurface24 p3WitnessWeights (galoisAlpha24 ctcmV2Rel p3WitnessControlsNew) <
        residualSurface24 p3WitnessWeights (galoisAlpha24 ctcmV2Rel p3WitnessControlsOld) ∧
      (0 : Int) ≤ residualSurface24 p3WitnessWeights (galoisAlpha24 ctcmV2Rel p3WitnessControlsNew) :=
  p3_ctcm24_inhabited

/-- info: 'PurpleControlCert.Proofs.p3_ctcm24_inhabited' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p3_ctcm24_inhabited

/-! ## Pillar P4: Biological Autoimmune-FPR, Via Negativa & Expand-Contract -/

example (fprHi fprLo leakHi leakLo cFp cFn : RatQ) :
    ImmuneAutoimmuneCostSpec fprHi fprLo leakHi leakLo cFp cFn :=
  p4_p12_autoimmune_fpr_equilibrium fprHi fprLo leakHi leakLo cFp cFn

/-- info: 'PurpleControlCert.Proofs.p4_p12_autoimmune_fpr_equilibrium' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p4_p12_autoimmune_fpr_equilibrium

example (ip : ImmuneProfile) (h : evalImmuneCalibration ip = true) :
    RatQ.le ip.fprLo ip.fprCap ∧
      RatQ.lt (immuneTotalCost ip.fprLo ip.leakLo ip.cFp ip.cFn)
        (immuneTotalCost ip.fprHi ip.leakHi ip.cFp ip.cFn) :=
  p4_evalImmuneCalibration_sound ip h

/-- info: 'PurpleControlCert.Proofs.p4_evalImmuneCalibration_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p4_evalImmuneCalibration_sound

example (m cHeur cFormal pHeur pFormal loss : RatQ) :
    ViaNegativaSubsumptionSpec m cHeur cFormal pHeur pFormal loss :=
  p4_p5_via_negativa_subsumption m cHeur cFormal pHeur pFormal loss

/-- info: 'PurpleControlCert.Proofs.p4_p5_via_negativa_subsumption' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p4_p5_via_negativa_subsumption

example (fpr0 lDisrupt pBug lLeak : RatQ) :
    ExpandContractAdvisorySpec fpr0 lDisrupt pBug lLeak :=
  p4_p6_expand_contract_advisory fpr0 lDisrupt pBug lLeak

/-- info: 'PurpleControlCert.Proofs.p4_p6_expand_contract_advisory' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p4_p6_expand_contract_advisory

example :
    ∃ ip : ImmuneProfile,
      evalImmuneCalibration ip = true ∧
        RatQ.le ip.fprLo ip.fprCap ∧
        RatQ.lt (immuneTotalCost ip.fprLo ip.leakLo ip.cFp ip.cFn)
          (immuneTotalCost ip.fprHi ip.leakHi ip.cFp ip.cFn) :=
  p4_immune_inhabited

/-- info: 'PurpleControlCert.Proofs.p4_immune_inhabited' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p4_immune_inhabited

/-! ## Pillar P5: RSI Covert Sabotage, Law 5D1 Decorrelation & m-Layer OWASP Gateways -/

example (pInstall pCover pProbe : RatQ) : RsiCovertProbeSpec pInstall pCover pProbe :=
  p5_p13_rsi_covert_sabotage_probe pInstall pCover pProbe

/-- info: 'PurpleControlCert.Proofs.p5_p13_rsi_covert_sabotage_probe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p5_p13_rsi_covert_sabotage_probe

example (k rhoCross rhoSame : RatQ)
    (hdCross : RatQ.lt RatQ.zero (kEffDen k rhoCross))
    (hdSame : RatQ.lt RatQ.zero (kEffDen k rhoSame)) :
    CrossFamilyDecorrelationSpec k rhoCross rhoSame hdCross hdSame :=
  p5_p14_cross_family_decorrelation k rhoCross rhoSame hdCross hdSame

/-- info: 'PurpleControlCert.Proofs.p5_p14_cross_family_decorrelation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p5_p14_cross_family_decorrelation

example (k : RatQ) (hk : RatQ.lt RatQ.zero k) (hd1 : RatQ.lt RatQ.zero (kEffDen k RatQ.one)) :
    RatQ.eqv (RatQ.divPos k (kEffDen k RatQ.one) hd1) RatQ.one :=
  p5_p14_same_family_rho_one_collapse k hk hd1

/-- info: 'PurpleControlCert.Proofs.p5_p14_same_family_rho_one_collapse' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p5_p14_same_family_rho_one_collapse

example (pLlm : RatQ) (layers : List RatQ) : MultiLayerOwaspGatewaySpec pLlm layers :=
  p5_p15_multilayer_owasp_gateway pLlm layers

/-- info: 'PurpleControlCert.Proofs.p5_p15_multilayer_owasp_gateway' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p5_p15_multilayer_owasp_gateway

example (pLlm p1 p2 p3 p4 : RatQ)
    (hllm : RatQ.lt RatQ.zero pLlm)
    (h1 : RatQ.le RatQ.zero p1 ∧ RatQ.le p1 RatQ.one)
    (h2 : RatQ.le RatQ.zero p2 ∧ RatQ.le p2 RatQ.one)
    (h3 : RatQ.le RatQ.zero p3 ∧ RatQ.le p3 RatQ.one)
    (h4 : RatQ.le RatQ.zero p4 ∧ RatQ.le p4 RatQ.one)
    (hstrict : RatQ.lt p2 RatQ.one) :
    RatQ.lt (RatQ.mul pLlm (ratListProd [p1, p2, p3, p4])) pLlm :=
  p5_p15_four_layer_owasp_specialization pLlm p1 p2 p3 p4 hllm h1 h2 h3 h4 hstrict

/-- info: 'PurpleControlCert.Proofs.p5_p15_four_layer_owasp_specialization' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p5_p15_four_layer_owasp_specialization

example (st : OwaspGatewayStack) (h : evalOwaspGatewayStack st = true) :
    RatQ.lt (compositeBypass st) st.pLlm :=
  p5_evalOwaspGatewayStack_sound st h

/-- info: 'PurpleControlCert.Proofs.p5_evalOwaspGatewayStack_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p5_evalOwaspGatewayStack_sound

example :
    ∃ cfg : RsiControlConfig,
      evalRsiProbeDominance cfg = true ∧
        RatQ.lt (undetectedSabotage cfg.pInstall cfg.pProbe)
          (undetectedSabotage cfg.pInstall cfg.pCover) :=
  p5_rsi_control_inhabited

/-- info: 'PurpleControlCert.Proofs.p5_rsi_control_inhabited' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p5_rsi_control_inhabited

example :
    ∃ st : OwaspGatewayStack,
      st.layers.length = 4 ∧
        evalOwaspGatewayStack st = true ∧
        RatQ.lt (compositeBypass st) st.pLlm :=
  p5_owasp_4layer_inhabited

/-- info: 'PurpleControlCert.Proofs.p5_owasp_4layer_inhabited' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.p5_owasp_4layer_inhabited

/-! ## Compositional Five-Pillar Capstone Crown -/

example (sys : PurpleControlSystem)
    (hP1_game : evalStackelbergAdmit sys.game = true)
    (hP1_pssu_d : RatQ.lt RatQ.zero sys.pssu.deltaPssu)
    (hP1_pssu_l : RatQ.lt RatQ.zero sys.pssu.loss)
    (hP1_fleet : evalFleetBreakeven sys.fleet = true)
    (hP1_mtti_lam : RatQ.lt RatQ.zero sys.mtti.lam)
    (hP1_mtti_lt : RatQ.lt sys.mtti.mttiNew sys.mtti.mttiOld)
    (hP2_ville : evalVilleTrajectory sys.eTraj = true)
    (hP2_pi0 : RatQ.lt RatQ.zero sys.confusion.pi)
    (hP2_pi1 : RatQ.lt sys.confusion.pi RatQ.one)
    (hP2_tpr : RatQ.lt RatQ.zero sys.confusion.tpr)
    (hP2_tnr_lt : RatQ.lt sys.confusion.tnrBad sys.confusion.tnrGood)
    (hP2_tnr_le : RatQ.le sys.confusion.tnrGood RatQ.one)
    (hP2_oracle_eps : RatQ.lt RatQ.zero sys.oracle.eps)
    (hP2_oracle_gc : RatQ.lt RatQ.zero (RatQ.add sys.oracle.gain sys.oracle.cErr))
    (hP3_w : ∀ t : Fin 24, (0 : Int) ≤ sys.weights t)
    (hP3_mono : maskLe24 sys.covOld sys.covNew)
    (hP3_new : ∃ t0 : Fin 24, sys.covOld t0 = false ∧ sys.covNew t0 = true ∧ (0 : Int) < sys.weights t0)
    (hP3_rat_add : RatQ.lt RatQ.zero sys.surfRat.cAdded)
    (hP3_rat_bound : RatQ.le (RatQ.add sys.surfRat.cOld sys.surfRat.cAdded) sys.surfRat.uTotal)
    (hP4_imm : evalImmuneCalibration sys.immune = true)
    (hP4_vn_m : RatQ.le (RatQ.ofNat 2) sys.viaNeg.m)
    (hP4_vn_drag : RatQ.lt sys.viaNeg.cFormal (RatQ.mul sys.viaNeg.m sys.viaNeg.cHeur))
    (hP4_vn_leak : RatQ.lt sys.viaNeg.pFormal sys.viaNeg.pHeur)
    (hP4_vn_loss : RatQ.lt RatQ.zero sys.viaNeg.loss)
    (hP4_ec : RatQ.lt (RatQ.mul sys.expandContract.pBug sys.expandContract.lLeak)
        (RatQ.mul sys.expandContract.fpr0 sys.expandContract.lDisrupt))
    (hP5_rsi_inst : RatQ.lt RatQ.zero sys.rsi.pInstall)
    (hP5_rsi_probe : RatQ.lt sys.rsi.pCover sys.rsi.pProbe)
    (hP5_ens_k : RatQ.le (RatQ.ofNat 2) sys.ensemble.k)
    (hP5_ens_rc : RatQ.le RatQ.zero sys.ensemble.rhoCross)
    (hP5_ens_lt : RatQ.lt sys.ensemble.rhoCross sys.ensemble.rhoSame)
    (hP5_owasp : evalOwaspGatewayStack sys.owasp = true) :
    ((RatQ.lt (stackelbergExpectedLossAfter sys.game) (stackelbergExpectedLossBefore sys.game) ∧
        RatQ.lt sys.game.asrAfter sys.game.asrBefore) ∧
      RatQ.lt (RatQ.mul sys.pssu.pStat sys.pssu.loss)
        (RatQ.mul (RatQ.add sys.pssu.pStat sys.pssu.deltaPssu) sys.pssu.loss) ∧
      RatQ.lt RatQ.zero
        (RatQ.sub (RatQ.mul sys.fleet.nFleet (RatQ.mul sys.fleet.pEsc sys.fleet.lPatch)) sys.fleet.cGate) ∧
      RatQ.lt (RatQ.mul sys.mtti.lam sys.mtti.mttiNew) (RatQ.mul sys.mtti.lam sys.mtti.mttiOld)) ∧
    ((∃ he : RatQ.lt RatQ.zero (eProcessValue sys.eTraj),
        RatQ.le (RatQ.divPos RatQ.one (eProcessValue sys.eTraj) he) sys.eTraj.alpha ∧
        RatQ.lt RatQ.zero sys.eTraj.alpha) ∧
      (∃ (hdBad : RatQ.lt RatQ.zero (ppvDen sys.confusion.pi sys.confusion.tpr sys.confusion.tnrBad))
         (hdGood : RatQ.lt RatQ.zero (ppvDen sys.confusion.pi sys.confusion.tpr sys.confusion.tnrGood)),
        RatQ.lt
          (RatQ.divPos (ppvNum sys.confusion.pi sys.confusion.tpr)
            (ppvDen sys.confusion.pi sys.confusion.tpr sys.confusion.tnrBad) hdBad)
          (RatQ.divPos (ppvNum sys.confusion.pi sys.confusion.tpr)
            (ppvDen sys.confusion.pi sys.confusion.tpr sys.confusion.tnrGood) hdGood)) ∧
      RatQ.lt (contaminatedValue sys.oracle) sys.oracle.gain) ∧
    ((∀ C T, maskLe24 (galoisAlpha24 sys.rel C) T ↔ maskLe24 C (galoisGamma24 sys.rel T)) ∧
      (∀ T c, galoisGamma24 sys.rel (galoisAlpha24 sys.rel (galoisGamma24 sys.rel T)) c =
        galoisGamma24 sys.rel T c) ∧
      (residualSurface24 sys.weights sys.covNew < residualSurface24 sys.weights sys.covOld ∧
        (0 : Int) ≤ residualSurface24 sys.weights sys.covNew) ∧
      (RatQ.lt (RatQ.sub sys.surfRat.uTotal (RatQ.add sys.surfRat.cOld sys.surfRat.cAdded))
        (RatQ.sub sys.surfRat.uTotal sys.surfRat.cOld) ∧
        RatQ.le RatQ.zero (RatQ.sub sys.surfRat.uTotal (RatQ.add sys.surfRat.cOld sys.surfRat.cAdded)))) ∧
    ((RatQ.le sys.immune.fprLo sys.immune.fprCap ∧
        RatQ.lt (immuneTotalCost sys.immune.fprLo sys.immune.leakLo sys.immune.cFp sys.immune.cFn)
          (immuneTotalCost sys.immune.fprHi sys.immune.leakHi sys.immune.cFp sys.immune.cFn)) ∧
      (RatQ.lt (RatQ.add sys.viaNeg.cFormal (RatQ.mul sys.viaNeg.pFormal sys.viaNeg.loss))
          (RatQ.add (RatQ.mul sys.viaNeg.m sys.viaNeg.cHeur) (RatQ.mul sys.viaNeg.pHeur sys.viaNeg.loss)) ∧
        RatQ.lt sys.viaNeg.cFormal (RatQ.mul sys.viaNeg.m sys.viaNeg.cHeur)) ∧
      RatQ.lt (RatQ.sub (RatQ.mul sys.expandContract.pBug sys.expandContract.lLeak)
        (RatQ.mul sys.expandContract.fpr0 sys.expandContract.lDisrupt)) RatQ.zero) ∧
    (RatQ.lt (undetectedSabotage sys.rsi.pInstall sys.rsi.pProbe)
        (undetectedSabotage sys.rsi.pInstall sys.rsi.pCover) ∧
      (∃ (hdC : RatQ.lt RatQ.zero (kEffDen sys.ensemble.k sys.ensemble.rhoCross))
         (hdS : RatQ.lt RatQ.zero (kEffDen sys.ensemble.k sys.ensemble.rhoSame)),
        RatQ.lt
          (RatQ.divPos sys.ensemble.k (kEffDen sys.ensemble.k sys.ensemble.rhoSame) hdS)
          (RatQ.divPos sys.ensemble.k (kEffDen sys.ensemble.k sys.ensemble.rhoCross) hdC)) ∧
      RatQ.lt (compositeBypass sys.owasp) sys.owasp.pLlm) :=
  purple_control_five_pillar_crown sys
    hP1_game hP1_pssu_d hP1_pssu_l hP1_fleet hP1_mtti_lam hP1_mtti_lt
    hP2_ville hP2_pi0 hP2_pi1 hP2_tpr hP2_tnr_lt hP2_tnr_le hP2_oracle_eps hP2_oracle_gc
    hP3_w hP3_mono hP3_new hP3_rat_add hP3_rat_bound
    hP4_imm hP4_vn_m hP4_vn_drag hP4_vn_leak hP4_vn_loss hP4_ec
    hP5_rsi_inst hP5_rsi_probe hP5_ens_k hP5_ens_rc hP5_ens_lt hP5_owasp

/-- info: 'PurpleControlCert.Proofs.purple_control_five_pillar_crown' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.purple_control_five_pillar_crown

example : ∃ sys : PurpleControlSystem, PurpleControlCrownConclusion sys :=
  purple_control_crown_inhabited

/-- info: 'PurpleControlCert.Proofs.purple_control_crown_inhabited' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.Proofs.purple_control_crown_inhabited

/-! ## Five Pillar-Complete Isolated Mutants (M01..M05) -/

example : ∀ g : StackelbergGame, m01CleanAdmit g = true → m01Safety g :=
  m01_clean_safe_universal

/-- info: 'PurpleControlCert.BugInjection.M01.m01_clean_safe_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.BugInjection.M01.m01_clean_safe_universal

example : ¬ (∀ g : StackelbergGame, m01BuggyAdmit g = true → m01Safety g) :=
  m01_buggy_not_safe

/-- info: 'PurpleControlCert.BugInjection.M01.m01_buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.BugInjection.M01.m01_buggy_not_safe

example : ∀ cp : ConfusionProfile, m02CleanAdmit cp = true → m02Safety cp :=
  m02_clean_safe_universal

/-- info: 'PurpleControlCert.BugInjection.M02.m02_clean_safe_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.BugInjection.M02.m02_clean_safe_universal

example : ¬ (∀ cp : ConfusionProfile, m02BuggyAdmit cp = true → m02Safety cp) :=
  m02_buggy_not_safe

/-- info: 'PurpleControlCert.BugInjection.M02.m02_buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.BugInjection.M02.m02_buggy_not_safe

example : ∀ cl : GaloisClaim, m03CleanAdmit cl = true → m03Safety cl :=
  m03_clean_safe_universal

/-- info: 'PurpleControlCert.BugInjection.M03.m03_clean_safe_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.BugInjection.M03.m03_clean_safe_universal

example : ¬ (∀ cl : GaloisClaim, m03BuggyAdmit cl = true → m03Safety cl) :=
  m03_buggy_not_safe

/-- info: 'PurpleControlCert.BugInjection.M03.m03_buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.BugInjection.M03.m03_buggy_not_safe

example : ∀ ip : ImmuneProfile, m04CleanAdmit ip = true → m04Safety ip :=
  m04_clean_safe_universal

/-- info: 'PurpleControlCert.BugInjection.M04.m04_clean_safe_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.BugInjection.M04.m04_clean_safe_universal

example : ¬ (∀ ip : ImmuneProfile, m04BuggyAdmit ip = true → m04Safety ip) :=
  m04_buggy_not_safe

/-- info: 'PurpleControlCert.BugInjection.M04.m04_buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.BugInjection.M04.m04_buggy_not_safe

example : ∀ e : CrossFamilyEnsemble, m05CleanAdmit e = true → m05Safety e :=
  m05_clean_safe_universal

/-- info: 'PurpleControlCert.BugInjection.M05.m05_clean_safe_universal' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.BugInjection.M05.m05_clean_safe_universal

example : ¬ (∀ e : CrossFamilyEnsemble, m05BuggyAdmit e = true → m05Safety e) :=
  m05_buggy_not_safe

/-- info: 'PurpleControlCert.BugInjection.M05.m05_buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.BugInjection.M05.m05_buggy_not_safe

example :
    (¬ ∀ g, m01BuggyAdmit g = true → m01Safety g) ∧
    (¬ ∀ cp, m02BuggyAdmit cp = true → m02Safety cp) ∧
    (¬ ∀ cl, m03BuggyAdmit cl = true → m03Safety cl) ∧
    (¬ ∀ ip, m04BuggyAdmit ip = true → m04Safety ip) ∧
    (¬ ∀ e, m05BuggyAdmit e = true → m05Safety e) :=
  bugInjection_five_mutants_all_separated

/-- info: 'PurpleControlCert.BugInjection.bugInjection_five_mutants_all_separated' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.BugInjection.bugInjection_five_mutants_all_separated

/-! ## WireJson LF-Hygiene Certificates -/

example (cs : List Char) :
    ConstellationCore.WireJson.noRawCrLfChars
      (ConstellationCore.WireJson.Golden.jsonEscapeChars cs) = true :=
  purplecontrolcert_wire_json_lf_hygiene cs

/-- info: 'PurpleControlCert.purplecontrolcert_wire_json_lf_hygiene' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.purplecontrolcert_wire_json_lf_hygiene

example (rows : List (List Char × List Char × Bool × List Char))
    (hpayloads : ∀ r, r ∈ rows → ConstellationCore.WireJson.noRawCrLfChars r.2.2.2 = true) :
    ConstellationCore.WireJson.noRawCrLfChars
      (ConstellationCore.WireJson.Golden.buildGoldenRowsChars rows) = true :=
  purplecontrolcert_golden_rows_lf_hygiene rows hpayloads

/-- info: 'PurpleControlCert.purplecontrolcert_golden_rows_lf_hygiene' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms PurpleControlCert.purplecontrolcert_golden_rows_lf_hygiene
