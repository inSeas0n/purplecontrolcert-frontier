import Vendor.ConstellationCoreSingle
import PurpleControlCert.Spec.SecuritySpec
import PurpleControlCert.Core
import PurpleControlCert.Proofs.StackelbergAdaptive
import PurpleControlCert.Proofs.AnytimeCalibration
import PurpleControlCert.Proofs.GaloisCoverage
import PurpleControlCert.Proofs.ImmuneEquilibrium
import PurpleControlCert.Proofs.RsiControlDecorrelation

/-!
# PurpleControlCert.Proofs.Compositional (Five-Pillar Capstone Crown)

Bundles all five pillars (`P1`–`P5`) into a unified `PurpleControlSystem`
configuration and proves:
1. `purple_control_five_pillar_crown`: genuine 5-pillar conjunction certifying
   P1 (Stackelberg `P7` + PSSU `P8` + Fleet `P17` + MTTI `P18`),
   P2 (Multi-step `List RatQ` Ville `P9` + Two-sided `TNR` `PPV` lift `P10` + Oracle purity `P16`),
   P3 (24-threat `CTCM-v2` Galois adjunction + idempotent closure + `FinSum` contraction + `P11`),
   P4 (Immune autoimmune-FPR `P12` + Via Negativa `P5` + Expand-Contract `P6`), and
   P5 (RSI covert probe `P13` + Law-`5D1` decorrelation `P14` + `m`-layer OWASP gateway `P15`).
2. `purple_control_crown_inhabited`: concrete non-vacuity inhabitant satisfying
   all 5 pillar hypotheses simultaneously.
-/

namespace PurpleControlCert.Proofs

open ConstellationCore
open ConstellationCore.RatQ
open PurpleControlCert.Spec
open PurpleControlCert.Core

/-- Unified five-pillar closed-loop Purple Control system state. -/
structure PurpleControlSystem where
  -- Pillar P1
  game : StackelbergGame
  pssu : PssuConfig
  fleet : FleetImmunizationConfig
  mtti : MttiConfig
  -- Pillar P2
  eTraj : EProcessTrajectory
  confusion : ConfusionProfile
  oracle : OraclePurityConfig
  -- Pillar P3
  rel : Fin 24 → Fin 24 → Bool
  weights : Fin 24 → Int
  covOld : ThreatMask24
  covNew : ThreatMask24
  surfRat : RationalSurfaceConfig
  -- Pillar P4
  immune : ImmuneProfile
  viaNeg : ViaNegativaPlan
  expandContract : ExpandContractGate
  -- Pillar P5
  rsi : RsiControlConfig
  ensemble : CrossFamilyEnsemble
  owasp : OwaspGatewayStack

/-- Full five-pillar conclusion conjoining all certified guarantees (`P1`–`P5`, laws `P5`–`P18`). -/
def PurpleControlCrownConclusion (sys : PurpleControlSystem) : Prop :=
  -- Pillar P1 conclusion (P7 + P8 + P17 + P18)
  ((RatQ.lt (stackelbergExpectedLossAfter sys.game) (stackelbergExpectedLossBefore sys.game) ∧
      RatQ.lt sys.game.asrAfter sys.game.asrBefore) ∧
    RatQ.lt (RatQ.mul sys.pssu.pStat sys.pssu.loss)
      (RatQ.mul (RatQ.add sys.pssu.pStat sys.pssu.deltaPssu) sys.pssu.loss) ∧
    RatQ.lt RatQ.zero
      (RatQ.sub (RatQ.mul sys.fleet.nFleet (RatQ.mul sys.fleet.pEsc sys.fleet.lPatch)) sys.fleet.cGate) ∧
    RatQ.lt (RatQ.mul sys.mtti.lam sys.mtti.mttiNew) (RatQ.mul sys.mtti.lam sys.mtti.mttiOld)) ∧
  -- Pillar P2 conclusion (Multi-step P9 + P10 + P16)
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
  -- Pillar P3 conclusion (24-threat Galois adjunction + idempotence + FinSum contraction + P11)
  ((∀ C T, maskLe24 (galoisAlpha24 sys.rel C) T ↔ maskLe24 C (galoisGamma24 sys.rel T)) ∧
    (∀ T c, galoisGamma24 sys.rel (galoisAlpha24 sys.rel (galoisGamma24 sys.rel T)) c =
      galoisGamma24 sys.rel T c) ∧
    (residualSurface24 sys.weights sys.covNew < residualSurface24 sys.weights sys.covOld ∧
      (0 : Int) ≤ residualSurface24 sys.weights sys.covNew) ∧
    (RatQ.lt (RatQ.sub sys.surfRat.uTotal (RatQ.add sys.surfRat.cOld sys.surfRat.cAdded))
      (RatQ.sub sys.surfRat.uTotal sys.surfRat.cOld) ∧
      RatQ.le RatQ.zero (RatQ.sub sys.surfRat.uTotal (RatQ.add sys.surfRat.cOld sys.surfRat.cAdded)))) ∧
  -- Pillar P4 conclusion (P12 + P5 + P6)
  ((RatQ.le sys.immune.fprLo sys.immune.fprCap ∧
      RatQ.lt (immuneTotalCost sys.immune.fprLo sys.immune.leakLo sys.immune.cFp sys.immune.cFn)
        (immuneTotalCost sys.immune.fprHi sys.immune.leakHi sys.immune.cFp sys.immune.cFn)) ∧
    (RatQ.lt (RatQ.add sys.viaNeg.cFormal (RatQ.mul sys.viaNeg.pFormal sys.viaNeg.loss))
        (RatQ.add (RatQ.mul sys.viaNeg.m sys.viaNeg.cHeur) (RatQ.mul sys.viaNeg.pHeur sys.viaNeg.loss)) ∧
      RatQ.lt sys.viaNeg.cFormal (RatQ.mul sys.viaNeg.m sys.viaNeg.cHeur)) ∧
    RatQ.lt (RatQ.sub (RatQ.mul sys.expandContract.pBug sys.expandContract.lLeak)
      (RatQ.mul sys.expandContract.fpr0 sys.expandContract.lDisrupt)) RatQ.zero) ∧
  -- Pillar P5 conclusion (P13 + P14 + m-layer P15)
  (RatQ.lt (undetectedSabotage sys.rsi.pInstall sys.rsi.pProbe)
      (undetectedSabotage sys.rsi.pInstall sys.rsi.pCover) ∧
    (∃ (hdC : RatQ.lt RatQ.zero (kEffDen sys.ensemble.k sys.ensemble.rhoCross))
       (hdS : RatQ.lt RatQ.zero (kEffDen sys.ensemble.k sys.ensemble.rhoSame)),
      RatQ.lt
        (RatQ.divPos sys.ensemble.k (kEffDen sys.ensemble.k sys.ensemble.rhoSame) hdS)
        (RatQ.divPos sys.ensemble.k (kEffDen sys.ensemble.k sys.ensemble.rhoCross) hdC)) ∧
    RatQ.lt (compositeBypass sys.owasp) sys.owasp.pLlm)

/-- Five-pillar compositional crown theorem: genuine conjunction of all five certified pillars (`P1`–`P5`). -/
theorem purple_control_five_pillar_crown (sys : PurpleControlSystem)
    -- P1 hypotheses
    (hP1_game : evalStackelbergAdmit sys.game = true)
    (hP1_pssu_d : RatQ.lt RatQ.zero sys.pssu.deltaPssu)
    (hP1_pssu_l : RatQ.lt RatQ.zero sys.pssu.loss)
    (hP1_fleet : evalFleetBreakeven sys.fleet = true)
    (hP1_mtti_lam : RatQ.lt RatQ.zero sys.mtti.lam)
    (hP1_mtti_lt : RatQ.lt sys.mtti.mttiNew sys.mtti.mttiOld)
    -- P2 hypotheses
    (hP2_ville : evalVilleTrajectory sys.eTraj = true)
    (hP2_pi0 : RatQ.lt RatQ.zero sys.confusion.pi)
    (hP2_pi1 : RatQ.lt sys.confusion.pi RatQ.one)
    (hP2_tpr : RatQ.lt RatQ.zero sys.confusion.tpr)
    (hP2_tnr_lt : RatQ.lt sys.confusion.tnrBad sys.confusion.tnrGood)
    (hP2_tnr_le : RatQ.le sys.confusion.tnrGood RatQ.one)
    (hP2_oracle_eps : RatQ.lt RatQ.zero sys.oracle.eps)
    (hP2_oracle_gc : RatQ.lt RatQ.zero (RatQ.add sys.oracle.gain sys.oracle.cErr))
    -- P3 hypotheses
    (hP3_w : ∀ t : Fin 24, (0 : Int) ≤ sys.weights t)
    (hP3_mono : maskLe24 sys.covOld sys.covNew)
    (hP3_new : ∃ t0 : Fin 24, sys.covOld t0 = false ∧ sys.covNew t0 = true ∧ (0 : Int) < sys.weights t0)
    (hP3_rat_add : RatQ.lt RatQ.zero sys.surfRat.cAdded)
    (hP3_rat_bound : RatQ.le (RatQ.add sys.surfRat.cOld sys.surfRat.cAdded) sys.surfRat.uTotal)
    -- P4 hypotheses
    (hP4_imm : evalImmuneCalibration sys.immune = true)
    (hP4_vn_m : RatQ.le (RatQ.ofNat 2) sys.viaNeg.m)
    (hP4_vn_drag : RatQ.lt sys.viaNeg.cFormal (RatQ.mul sys.viaNeg.m sys.viaNeg.cHeur))
    (hP4_vn_leak : RatQ.lt sys.viaNeg.pFormal sys.viaNeg.pHeur)
    (hP4_vn_loss : RatQ.lt RatQ.zero sys.viaNeg.loss)
    (hP4_ec : RatQ.lt (RatQ.mul sys.expandContract.pBug sys.expandContract.lLeak)
        (RatQ.mul sys.expandContract.fpr0 sys.expandContract.lDisrupt))
    -- P5 hypotheses
    (hP5_rsi_inst : RatQ.lt RatQ.zero sys.rsi.pInstall)
    (hP5_rsi_probe : RatQ.lt sys.rsi.pCover sys.rsi.pProbe)
    (hP5_ens_k : RatQ.le (RatQ.ofNat 2) sys.ensemble.k)
    (hP5_ens_rc : RatQ.le RatQ.zero sys.ensemble.rhoCross)
    (hP5_ens_lt : RatQ.lt sys.ensemble.rhoCross sys.ensemble.rhoSame)
    (hP5_owasp : evalOwaspGatewayStack sys.owasp = true) :
    PurpleControlCrownConclusion sys := by
  unfold PurpleControlCrownConclusion
  -- Discharge all 5 pillars directly
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact
      ⟨p1_evalStackelbergAdmit_sound sys.game hP1_game,
       p1_p8_adaptive_pssu_dominance sys.pssu.pStat sys.pssu.deltaPssu sys.pssu.loss hP1_pssu_d hP1_pssu_l,
       p1_evalFleetBreakeven_sound sys.fleet hP1_fleet,
       p1_p18_mtti_exposure_contraction sys.mtti.lam sys.mtti.mttiOld sys.mtti.mttiNew hP1_mtti_lam hP1_mtti_lt⟩
  · have hBadLe1 : RatQ.le sys.confusion.tnrBad RatQ.one :=
      RatQ.le_trans (RatQ.le_of_lt hP2_tnr_lt) hP2_tnr_le
    have hdBad : RatQ.lt RatQ.zero (ppvDen sys.confusion.pi sys.confusion.tpr sys.confusion.tnrBad) :=
      p2_ppvDen_pos hP2_pi0 hP2_pi1 hP2_tpr hBadLe1
    have hdGood : RatQ.lt RatQ.zero (ppvDen sys.confusion.pi sys.confusion.tpr sys.confusion.tnrGood) :=
      p2_ppvDen_pos hP2_pi0 hP2_pi1 hP2_tpr hP2_tnr_le
    exact
      ⟨p2_evalVilleTrajectory_sound sys.eTraj hP2_ville,
       ⟨hdBad, hdGood,
         p2_p10_two_sided_tnr_ppv_lift sys.confusion.pi sys.confusion.tpr
           sys.confusion.tnrBad sys.confusion.tnrGood hdBad hdGood
           hP2_pi0 hP2_pi1 hP2_tpr hP2_tnr_lt hP2_tnr_le⟩,
       p2_p16_exact_oracle_purity sys.oracle.eps sys.oracle.cErr sys.oracle.gain
         hP2_oracle_eps hP2_oracle_gc⟩
  · exact
      ⟨fun C T => p3_ctcm24_galois_adjunction sys.rel C T,
       fun T c => p3_ctcm24_gamma_alpha_gamma_eq sys.rel T c,
       p3_ctcm24_residual_contraction sys.weights sys.covOld sys.covNew hP3_w hP3_mono hP3_new,
       p3_p11_galois_residual_contraction sys.surfRat.uTotal sys.surfRat.cOld sys.surfRat.cAdded
         hP3_rat_add hP3_rat_bound⟩
  · exact
      ⟨p4_evalImmuneCalibration_sound sys.immune hP4_imm,
       p4_p5_via_negativa_subsumption sys.viaNeg.m sys.viaNeg.cHeur sys.viaNeg.cFormal
         sys.viaNeg.pHeur sys.viaNeg.pFormal sys.viaNeg.loss
         hP4_vn_m hP4_vn_drag hP4_vn_leak hP4_vn_loss,
       p4_p6_expand_contract_advisory sys.expandContract.fpr0 sys.expandContract.lDisrupt
         sys.expandContract.pBug sys.expandContract.lLeak hP4_ec⟩
  · have hdC : RatQ.lt RatQ.zero (kEffDen sys.ensemble.k sys.ensemble.rhoCross) :=
      p5_kEffDen_pos hP5_ens_k hP5_ens_rc
    have hdS : RatQ.lt RatQ.zero (kEffDen sys.ensemble.k sys.ensemble.rhoSame) :=
      p5_kEffDen_pos hP5_ens_k (RatQ.le_trans hP5_ens_rc (RatQ.le_of_lt hP5_ens_lt))
    exact
      ⟨p5_p13_rsi_covert_sabotage_probe sys.rsi.pInstall sys.rsi.pCover sys.rsi.pProbe
         hP5_rsi_inst hP5_rsi_probe,
       ⟨hdC, hdS,
         p5_p14_cross_family_decorrelation sys.ensemble.k sys.ensemble.rhoCross sys.ensemble.rhoSame
           hdC hdS hP5_ens_k hP5_ens_rc hP5_ens_lt⟩,
       p5_evalOwaspGatewayStack_sound sys.owasp hP5_owasp⟩

/-- Concrete `PurpleControlSystem` inhabitant witnessing non-vacuity of all 5 pillars simultaneously. -/
def purpleControlCrownWitness : PurpleControlSystem :=
  { game := p1WitnessGame
    pssu := { pStat := RatQ.mkQ 1 50, deltaPssu := RatQ.mkQ 4 5, loss := RatQ.ofNat 100 }
    fleet := { nFleet := RatQ.ofNat 96, pEsc := RatQ.mkQ 1 10, lPatch := RatQ.ofNat 10, cGate := RatQ.ofNat 3 }
    mtti := { lam := RatQ.ofNat 5, mttiOld := RatQ.ofNat 10, mttiNew := RatQ.ofNat 2 }
    eTraj := p2WitnessTrajectory
    confusion := p2WitnessConfusion
    oracle := { eps := RatQ.mkQ 1 10, cErr := RatQ.ofNat 20, gain := RatQ.ofNat 10 }
    rel := ctcmV2Rel
    weights := p3WitnessWeights
    covOld := galoisAlpha24 ctcmV2Rel p3WitnessControlsOld
    covNew := galoisAlpha24 ctcmV2Rel p3WitnessControlsNew
    surfRat := { uTotal := RatQ.ofNat 24, cOld := RatQ.ofNat 16, cAdded := RatQ.ofNat 8 }
    immune := p4WitnessImmune
    viaNeg := { m := RatQ.ofNat 4, cHeur := RatQ.ofNat 3, cFormal := RatQ.ofNat 2,
                pHeur := RatQ.mkQ 1 5, pFormal := RatQ.mkQ 1 50, loss := RatQ.ofNat 50 }
    expandContract := { fpr0 := RatQ.mkQ 1 5, lDisrupt := RatQ.ofNat 100,
                        pBug := RatQ.mkQ 1 50, lLeak := RatQ.ofNat 50 }
    rsi := p5WitnessRsi
    ensemble := { k := RatQ.ofNat 3, rhoCross := RatQ.mkQ 1 10, rhoSame := RatQ.mkQ 9 10 }
    owasp := p5WitnessOwasp4 }

/-- Non-vacuity crown theorem: discharges all 31 hypotheses of `purple_control_five_pillar_crown` on `purpleControlCrownWitness` to inhabit the full 5-pillar conjunction. -/
theorem purple_control_crown_inhabited :
    ∃ sys : PurpleControlSystem, PurpleControlCrownConclusion sys := by
  refine ⟨purpleControlCrownWitness, ?_⟩
  have hP3_mono : maskLe24 purpleControlCrownWitness.covOld purpleControlCrownWitness.covNew :=
    (p3_maskLe24Bool_iff _ _).mp (by decide)
  have hP3_new :
      ∃ t0 : Fin 24,
        purpleControlCrownWitness.covOld t0 = false ∧
        purpleControlCrownWitness.covNew t0 = true ∧
        (0 : Int) < purpleControlCrownWitness.weights t0 :=
    ⟨⟨16, by decide⟩, by decide, by decide, by decide⟩
  exact purple_control_five_pillar_crown purpleControlCrownWitness
    -- P1 (6 hypotheses)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    -- P2 (8 hypotheses)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    -- P3 (5 hypotheses)
    (fun _ => (by decide : (0 : Int) ≤ 1)) hP3_mono hP3_new (by decide) (by decide)
    -- P4 (6 hypotheses)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    -- P5 (6 hypotheses)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end PurpleControlCert.Proofs
