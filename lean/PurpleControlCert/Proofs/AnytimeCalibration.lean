import Vendor.ConstellationCoreSingle
import PurpleControlCert.Spec.SecuritySpec
import PurpleControlCert.Core
import PurpleControlCert.Spec.AnytimeCalibration

/-!
# PurpleControlCert.Proofs.AnytimeCalibration (Pillar P2)

Certifies:
- `P9`: Ville single-step & multi-step `List RatQ` e-process trajectory optional-stopping bound
- Multi-step supermartingale expectation preservation (`eProcessValue tr <= initWealth`)
- `P10`: Two-sided `TNR` recovery strict `PPV` lift under positive base rate
- `P16`: Exact-oracle purity strictly dominating contaminated surrogates
- Concrete non-vacuity inhabitants (`p2_confusion_inhabited`, `p2_eprocess_trajectory_inhabited`)
-/

namespace PurpleControlCert.Proofs

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.CertComb
open PurpleControlCert.Spec
open PurpleControlCert.Core

/-- Law `P9` (Single-Step): Ville anytime-valid false-alarm bound `1 / eVal <= alpha ∧ 0 < alpha`. -/
theorem p2_p9_ville_single_step (eVal alpha : RatQ) (he : RatQ.lt RatQ.zero eVal) :
    VilleAnytimeBoundSpec eVal alpha he := by
  intro hprod
  have hle : RatQ.le (RatQ.divPos RatQ.one eVal he) alpha :=
    (RatQ.divPos_le_iff RatQ.one eVal alpha he).mpr
      (RatQ.le_of_eqv_right (RatQ.mul_comm_eqv eVal alpha) hprod)
  have hdiv_pos : RatQ.lt RatQ.zero (RatQ.divPos RatQ.one eVal he) := by
    have h1 : RatQ.lt (RatQ.mul RatQ.zero eVal) RatQ.one := by
      have hz : RatQ.eqv (RatQ.mul RatQ.zero eVal) RatQ.zero := by
        unfold RatQ.eqv RatQ.mul RatQ.zero RatQ.ofInt
        simp only [Int.zero_mul]
      exact pcc_rat_lt_of_eqv_left (RatQ.eqv_symm hz) (by decide)
    exact (pcc_rat_lt_divPos_iff RatQ.one eVal RatQ.zero he).mpr h1
  exact ⟨hle, RatQ.lt_of_lt_of_le hdiv_pos hle⟩

/-- Multi-step `List RatQ` e-process trajectory optional-stopping product bound. -/
theorem p2_eprocess_multistep_ville_bound (tr : EProcessTrajectory)
    (hinit : RatQ.lt RatQ.zero tr.initWealth)
    (hpos : ∀ f, f ∈ tr.factors → RatQ.lt RatQ.zero f)
    (hstop : RatQ.le RatQ.one (RatQ.mul (eProcessValue tr) tr.alpha)) :
    ∃ he : RatQ.lt RatQ.zero (eProcessValue tr),
      RatQ.le (RatQ.divPos RatQ.one (eProcessValue tr) he) tr.alpha ∧
        RatQ.lt RatQ.zero tr.alpha := by
  have he : RatQ.lt RatQ.zero (eProcessValue tr) :=
    RatQ.mul_pos hinit (pcc_ratListProd_pos tr.factors hpos)
  exact ⟨he, p2_p9_ville_single_step (eProcessValue tr) tr.alpha he hstop⟩

/-- Soundness of executable `evalVilleTrajectory`. -/
theorem p2_evalVilleTrajectory_sound (tr : EProcessTrajectory)
    (h : evalVilleTrajectory tr = true) :
    ∃ he : RatQ.lt RatQ.zero (eProcessValue tr),
      RatQ.le (RatQ.divPos RatQ.one (eProcessValue tr) he) tr.alpha ∧
        RatQ.lt RatQ.zero tr.alpha := by
  unfold evalVilleTrajectory at h
  have h12 := bool_and_left h
  have h3 := bool_and_right h
  have hinit : RatQ.lt RatQ.zero tr.initWealth := (RatQ.bltRat_iff _ _).mp (bool_and_left h12)
  have hall_bool := bool_and_right h12
  have hpos : ∀ f, f ∈ tr.factors → RatQ.lt RatQ.zero f := fun f hf =>
    (RatQ.bltRat_iff _ _).mp (checkAll_sound (fun x => RatQ.bltRat RatQ.zero x) tr.factors hall_bool f hf)
  have hstop : RatQ.le RatQ.one (RatQ.mul (eProcessValue tr) tr.alpha) :=
    (RatQ.bleRat_iff _ _).mp h3
  exact p2_eprocess_multistep_ville_bound tr hinit hpos hstop

/-- Multi-step supermartingale expectation preservation: factors in `[0, 1]` keep expected wealth `<= initWealth`. -/
theorem p2_eprocess_supermartingale_le_init (tr : EProcessTrajectory)
    (hinit : RatQ.le RatQ.zero tr.initWealth)
    (hfac : ∀ f, f ∈ tr.factors → RatQ.le RatQ.zero f ∧ RatQ.le f RatQ.one) :
    RatQ.le (eProcessValue tr) tr.initWealth := by
  have hprod_le : RatQ.le (ratListProd tr.factors) RatQ.one :=
    pcc_ratListProd_le_one tr.factors hfac
  have h1 : RatQ.le (RatQ.mul tr.initWealth (ratListProd tr.factors))
      (RatQ.mul tr.initWealth RatQ.one) :=
    RatQ.mul_le_mul_of_nonneg_left hprod_le hinit
  exact RatQ.le_trans h1 (RatQ.le_of_eqv (RatQ.mul_one_eqv tr.initWealth))

/-- Helper: under `pi in (0, 1)`, `tpr > 0`, `tnr <= 1`, the `PPV` denominator is strictly positive. -/
theorem p2_ppvDen_pos {pi tpr tnr : RatQ}
    (hpi0 : RatQ.lt RatQ.zero pi)
    (hpi1 : RatQ.lt pi RatQ.one)
    (htpr : RatQ.lt RatQ.zero tpr)
    (htnr1 : RatQ.le tnr RatQ.one) :
    RatQ.lt RatQ.zero (ppvDen pi tpr tnr) := by
  unfold ppvDen
  have hterm1 : RatQ.lt RatQ.zero (RatQ.mul pi tpr) := RatQ.mul_pos hpi0 htpr
  have h1mpi : RatQ.le RatQ.zero (RatQ.sub RatQ.one pi) :=
    RatQ.le_of_lt (pcc_rat_sub_pos_of_lt hpi1)
  have h1mtnr : RatQ.le RatQ.zero (RatQ.sub RatQ.one tnr) :=
    pcc_rat_sub_nonneg_of_le htnr1
  have hterm2 : RatQ.le RatQ.zero (RatQ.mul (RatQ.sub RatQ.one pi) (RatQ.sub RatQ.one tnr)) :=
    RatQ.mul_nonneg h1mpi h1mtnr
  exact pcc_rat_add_pos_nonneg hterm1 hterm2

/-- Law `P10`: Two-sided `TNR` recovery strictly lifts `PPV` under positive base rate and `TPR > 0`. -/
theorem p2_p10_two_sided_tnr_ppv_lift (pi tpr tnrBad tnrGood : RatQ)
    (hdBad : RatQ.lt RatQ.zero (ppvDen pi tpr tnrBad))
    (hdGood : RatQ.lt RatQ.zero (ppvDen pi tpr tnrGood)) :
    TwoSidedTnrPpvLiftSpec pi tpr tnrBad tnrGood hdBad hdGood := by
  intro hpi0 hpi1 htpr hlt _
  have hnum_pos : RatQ.lt RatQ.zero (RatQ.mul pi tpr) := RatQ.mul_pos hpi0 htpr
  have h1mpi_pos : RatQ.lt RatQ.zero (RatQ.sub RatQ.one pi) := pcc_rat_sub_pos_of_lt hpi1
  have hsub_lt : RatQ.lt (RatQ.sub RatQ.one tnrGood) (RatQ.sub RatQ.one tnrBad) :=
    pcc_rat_sub_lt_sub_of_lt_right hlt
  have hfp_lt : RatQ.lt
      (RatQ.mul (RatQ.sub RatQ.one pi) (RatQ.sub RatQ.one tnrGood))
      (RatQ.mul (RatQ.sub RatQ.one pi) (RatQ.sub RatQ.one tnrBad)) :=
    pcc_rat_mul_lt_mul_of_pos_left hsub_lt h1mpi_pos
  have hden_lt : RatQ.lt (ppvDen pi tpr tnrGood) (ppvDen pi tpr tnrBad) :=
    pcc_rat_add_lt_add_left hfp_lt (RatQ.mul pi tpr)
  exact pcc_rat_divPos_lt_divPos_of_den_gt hnum_pos hdGood hdBad hden_lt

/-- Law `P16`: Exact-oracle purity strictly dominates any positive surrogate contamination `eps > 0`. -/
theorem p2_p16_exact_oracle_purity (eps cErr gain : RatQ) :
    ExactOraclePuritySpec eps cErr gain := by
  intro heps hgc
  have hdrop : RatQ.lt RatQ.zero (RatQ.mul eps (RatQ.add gain cErr)) :=
    RatQ.mul_pos heps hgc
  -- Show `gain - ((1 - eps) * gain - eps * cErr) == eps * (gain + cErr) > 0`
  have hdiff_pos :
      RatQ.lt RatQ.zero
        (RatQ.sub gain (RatQ.sub (RatQ.mul (RatQ.sub RatQ.one eps) gain) (RatQ.mul eps cErr))) := by
    have heqv :
        RatQ.eqv
          (RatQ.mul eps (RatQ.add gain cErr))
          (RatQ.sub gain (RatQ.sub (RatQ.mul (RatQ.sub RatQ.one eps) gain) (RatQ.mul eps cErr))) := by
      unfold RatQ.eqv RatQ.sub RatQ.add RatQ.neg RatQ.mul RatQ.one RatQ.ofInt
      simp only [Int.natCast_mul, Int.natCast_one, Int.one_mul, Int.mul_one, Int.neg_mul]
      -- Both sides are exact integer polynomial identities over (eps, gain, cErr)
      have hL :
          eps.num * (gain.num * (cErr.den : Int) + cErr.num * (gain.den : Int)) *
            ((gain.den : Int) * (((eps.den : Int) * (gain.den : Int)) * ((eps.den : Int) * (cErr.den : Int)))) =
          (eps.num * gain.num * (cErr.den : Int) + eps.num * cErr.num * (gain.den : Int)) *
            ((gain.den : Int) * (eps.den : Int) * (gain.den : Int) * (eps.den : Int) * (cErr.den : Int)) := by
        rw [Int.mul_add]
        have h1 : eps.num * (gain.num * (cErr.den : Int)) = eps.num * gain.num * (cErr.den : Int) :=
          (Int.mul_assoc _ _ _).symm
        have h2 : eps.num * (cErr.num * (gain.den : Int)) = eps.num * cErr.num * (gain.den : Int) :=
          (Int.mul_assoc _ _ _).symm
        have h3 : (gain.den : Int) * ((eps.den : Int) * (gain.den : Int) * ((eps.den : Int) * (cErr.den : Int))) =
            (gain.den : Int) * (eps.den : Int) * (gain.den : Int) * (eps.den : Int) * (cErr.den : Int) := by
          rw [← Int.mul_assoc (gain.den : Int) ((eps.den : Int) * (gain.den : Int)) ((eps.den : Int) * (cErr.den : Int)),
            ← Int.mul_assoc (gain.den : Int) (eps.den : Int) (gain.den : Int),
            ← Int.mul_assoc ((gain.den : Int) * (eps.den : Int) * (gain.den : Int)) (eps.den : Int) (cErr.den : Int)]
        rw [h1, h2, h3]
      have hinner :
          gain.num * (((eps.den : Int) * (gain.den : Int)) * ((eps.den : Int) * (cErr.den : Int))) +
            -((((eps.den : Int) + -eps.num) * gain.num * ((eps.den : Int) * (cErr.den : Int)) +
              -(eps.num * cErr.num * ((eps.den : Int) * (gain.den : Int)))) * (gain.den : Int)) =
          eps.num * gain.num * ((eps.den : Int) * (cErr.den : Int)) * (gain.den : Int) +
            eps.num * cErr.num * ((eps.den : Int) * (gain.den : Int)) * (gain.den : Int) := by
        rw [Int.add_mul, Int.neg_add, Int.neg_mul, Int.neg_neg]
        have hsub_inner :
            -(((eps.den : Int) + -eps.num) * gain.num * ((eps.den : Int) * (cErr.den : Int)) * (gain.den : Int)) =
            -((eps.den : Int) * gain.num * ((eps.den : Int) * (cErr.den : Int)) * (gain.den : Int)) +
              eps.num * gain.num * ((eps.den : Int) * (cErr.den : Int)) * (gain.den : Int) := by
          rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.neg_mul, Int.neg_mul, Int.neg_mul, Int.neg_add, Int.neg_neg]
        have heq1 :
            gain.num * ((eps.den : Int) * (gain.den : Int) * ((eps.den : Int) * (cErr.den : Int))) =
            (eps.den : Int) * gain.num * ((eps.den : Int) * (cErr.den : Int)) * (gain.den : Int) := by
          rw [← Int.mul_assoc gain.num ((eps.den : Int) * (gain.den : Int)) ((eps.den : Int) * (cErr.den : Int)),
            ← Int.mul_assoc gain.num (eps.den : Int) (gain.den : Int),
            Int.mul_comm gain.num (eps.den : Int),
            Int.mul_assoc ((eps.den : Int) * gain.num) (gain.den : Int) ((eps.den : Int) * (cErr.den : Int)),
            Int.mul_comm (gain.den : Int) ((eps.den : Int) * (cErr.den : Int)),
            ← Int.mul_assoc]
        rw [hsub_inner, heq1, ← Int.add_assoc, ← Int.add_assoc, Int.add_right_neg, Int.zero_add]
      have hR :
          (gain.num * (((eps.den : Int) * (gain.den : Int)) * ((eps.den : Int) * (cErr.den : Int))) +
            -((((eps.den : Int) + -eps.num) * gain.num * ((eps.den : Int) * (cErr.den : Int)) +
              -(eps.num * cErr.num * ((eps.den : Int) * (gain.den : Int)))) * (gain.den : Int))) *
            ((eps.den : Int) * ((gain.den : Int) * (cErr.den : Int))) =
          (eps.num * gain.num * (cErr.den : Int) + eps.num * cErr.num * (gain.den : Int)) *
            ((gain.den : Int) * (eps.den : Int) * (gain.den : Int) * (eps.den : Int) * (cErr.den : Int)) := by
        rw [hinner, Int.add_mul]
        have ht1 :
            eps.num * gain.num * ((eps.den : Int) * (cErr.den : Int)) * (gain.den : Int) *
              ((eps.den : Int) * ((gain.den : Int) * (cErr.den : Int))) =
            eps.num * gain.num * (cErr.den : Int) *
              ((gain.den : Int) * (eps.den : Int) * (gain.den : Int) * (eps.den : Int) * (cErr.den : Int)) := by
          rw [Int.mul_comm (eps.den : Int) (cErr.den : Int),
            ← Int.mul_assoc (eps.num * gain.num) (cErr.den : Int) (eps.den : Int),
            Int.mul_assoc (eps.num * gain.num * (cErr.den : Int)) (eps.den : Int) (gain.den : Int),
            Int.mul_comm (eps.den : Int) (gain.den : Int),
            Int.mul_assoc (eps.num * gain.num * (cErr.den : Int)) ((gain.den : Int) * (eps.den : Int))
              ((eps.den : Int) * ((gain.den : Int) * (cErr.den : Int)))]
          have hd :
              (gain.den : Int) * (eps.den : Int) * ((eps.den : Int) * ((gain.den : Int) * (cErr.den : Int))) =
              (gain.den : Int) * (eps.den : Int) * (gain.den : Int) * (eps.den : Int) * (cErr.den : Int) := by
            rw [← Int.mul_assoc (eps.den : Int) (gain.den : Int) (cErr.den : Int),
              Int.mul_comm (eps.den : Int) (gain.den : Int),
              ← Int.mul_assoc ((gain.den : Int) * (eps.den : Int)) ((gain.den : Int) * (eps.den : Int)) (cErr.den : Int),
              ← Int.mul_assoc ((gain.den : Int) * (eps.den : Int)) (gain.den : Int) (eps.den : Int)]
          rw [hd]
        have ht2 :
            eps.num * cErr.num * ((eps.den : Int) * (gain.den : Int)) * (gain.den : Int) *
              ((eps.den : Int) * ((gain.den : Int) * (cErr.den : Int))) =
            eps.num * cErr.num * (gain.den : Int) *
              ((gain.den : Int) * (eps.den : Int) * (gain.den : Int) * (eps.den : Int) * (cErr.den : Int)) := by
          rw [Int.mul_comm (eps.den : Int) (gain.den : Int),
            ← Int.mul_assoc (eps.num * cErr.num) (gain.den : Int) (eps.den : Int),
            Int.mul_assoc (eps.num * cErr.num * (gain.den : Int)) (eps.den : Int) (gain.den : Int),
            Int.mul_comm (eps.den : Int) (gain.den : Int),
            Int.mul_assoc (eps.num * cErr.num * (gain.den : Int)) ((gain.den : Int) * (eps.den : Int))
              ((eps.den : Int) * ((gain.den : Int) * (cErr.den : Int)))]
          have hd :
              (gain.den : Int) * (eps.den : Int) * ((eps.den : Int) * ((gain.den : Int) * (cErr.den : Int))) =
              (gain.den : Int) * (eps.den : Int) * (gain.den : Int) * (eps.den : Int) * (cErr.den : Int) := by
            rw [← Int.mul_assoc (eps.den : Int) (gain.den : Int) (cErr.den : Int),
              Int.mul_comm (eps.den : Int) (gain.den : Int),
              ← Int.mul_assoc ((gain.den : Int) * (eps.den : Int)) ((gain.den : Int) * (eps.den : Int)) (cErr.den : Int),
              ← Int.mul_assoc ((gain.den : Int) * (eps.den : Int)) (gain.den : Int) (eps.den : Int)]
          rw [hd]
        rw [ht1, ht2, ← Int.add_mul]
      rw [hL, hR]
    exact pcc_rat_lt_of_eqv_right heqv hdrop
  exact pcc_rat_lt_of_sub_pos hdiff_pos

/-- Concrete non-vacuity inhabitants for Pillar P2 (`ConfusionProfile` and multi-step `EProcessTrajectory`). -/
def p2WitnessConfusion : ConfusionProfile :=
  { pi := RatQ.mkQ 1 5
    tpr := RatQ.mkQ 9 10
    tnrBad := RatQ.mkQ 1 10
    tnrGood := RatQ.mkQ 9 10 }

def p2WitnessTrajectory : EProcessTrajectory :=
  { initWealth := RatQ.one
    factors := [RatQ.mkQ 5 2, RatQ.mkQ 2 1, RatQ.mkQ 4 1]
    alpha := RatQ.mkQ 1 20 }

theorem p2_confusion_inhabited :
    ∃ cp : ConfusionProfile,
      evalTwoSidedTnrLift cp = true ∧
        ∃ (hdBad : RatQ.lt RatQ.zero (ppvDen cp.pi cp.tpr cp.tnrBad))
          (hdGood : RatQ.lt RatQ.zero (ppvDen cp.pi cp.tpr cp.tnrGood)),
          RatQ.lt
            (RatQ.divPos (ppvNum cp.pi cp.tpr) (ppvDen cp.pi cp.tpr cp.tnrBad) hdBad)
            (RatQ.divPos (ppvNum cp.pi cp.tpr) (ppvDen cp.pi cp.tpr cp.tnrGood) hdGood) := by
  refine ⟨p2WitnessConfusion, by decide, ?_⟩
  have hdBad : RatQ.lt RatQ.zero (ppvDen p2WitnessConfusion.pi p2WitnessConfusion.tpr p2WitnessConfusion.tnrBad) := by
    decide
  have hdGood : RatQ.lt RatQ.zero (ppvDen p2WitnessConfusion.pi p2WitnessConfusion.tpr p2WitnessConfusion.tnrGood) := by
    decide
  exact ⟨hdBad, hdGood,
    p2_p10_two_sided_tnr_ppv_lift _ _ _ _ hdBad hdGood
      (by decide) (by decide) (by decide) (by decide) (by decide)⟩

theorem p2_eprocess_trajectory_inhabited :
    ∃ tr : EProcessTrajectory,
      tr.factors.length = 3 ∧
        evalVilleTrajectory tr = true ∧
        ∃ he : RatQ.lt RatQ.zero (eProcessValue tr),
          RatQ.le (RatQ.divPos RatQ.one (eProcessValue tr) he) tr.alpha ∧
            RatQ.lt RatQ.zero tr.alpha := by
  exact ⟨p2WitnessTrajectory, rfl, by decide, p2_evalVilleTrajectory_sound p2WitnessTrajectory (by decide)⟩

end PurpleControlCert.Proofs
