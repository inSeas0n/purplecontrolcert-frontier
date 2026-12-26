import Vendor.ConstellationCoreSingle
import PurpleControlCert.Spec.SecuritySpec
import PurpleControlCert.Core
import PurpleControlCert.Spec.StackelbergAdaptive

/-!
# PurpleControlCert.Proofs.StackelbergAdaptive (Pillar P1)

Certifies laws `P7` (Stackelberg adaptive immunization), `P8` (adaptive PSSU
dominance), `P17` (constellation fleet `AF-7` break-even), `P18` (MTTI exposure
integral contraction), `CertComb.checkAll` batch soundness, and a concrete
non-vacuity `StackelbergGame` inhabitant.
-/

namespace PurpleControlCert.Proofs

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.CertComb
open PurpleControlCert.Spec
open PurpleControlCert.Core

/-- Law `P7`: Root-class Stackelberg immunization strictly cuts expected loss and adaptive ASR. -/
theorem p1_p7_stackelberg_immunization
    (asrBefore asrAfter cBreach cImm : RatQ)
    (hc : RatQ.lt RatQ.zero cBreach) :
    StackelbergImmunizationSpec asrBefore asrAfter cBreach cImm hc := by
  intro hcImm hgap
  have hmul : RatQ.lt cImm (RatQ.mul (RatQ.sub asrBefore asrAfter) cBreach) :=
    (pcc_rat_divPos_lt_iff cImm cBreach (RatQ.sub asrBefore asrAfter) hc).mp hgap
  have hsub_pos : RatQ.lt RatQ.zero (RatQ.mul (RatQ.sub asrBefore asrAfter) cBreach) :=
    pcc_rat_lt_trans hcImm hmul
  have hasr_sub_pos : RatQ.lt RatQ.zero (RatQ.sub asrBefore asrAfter) := by
    have hsub_num : (0 : Int) < (RatQ.mul (RatQ.sub asrBefore asrAfter) cBreach).num :=
      RatQ.pos_num_of_zero_lt hsub_pos
    have hcn : (0 : Int) < cBreach.num := RatQ.pos_num_of_zero_lt hc
    have hmul_pos : (0 : Int) * cBreach.num < (RatQ.sub asrBefore asrAfter).num * cBreach.num := by
      rw [Int.zero_mul]
      exact hsub_num
    have hnum_pos : (0 : Int) < (RatQ.sub asrBefore asrAfter).num :=
      RatQ.int_lt_of_mul_lt_mul_right hmul_pos hcn
    exact (pcc_rat_zero_lt_iff (RatQ.sub asrBefore asrAfter)).mpr hnum_pos
  have hasr_lt : RatQ.lt asrAfter asrBefore := pcc_rat_lt_of_sub_pos hasr_sub_pos
  have hloss_lt : RatQ.lt (RatQ.add (RatQ.mul asrAfter cBreach) cImm) (RatQ.mul asrBefore cBreach) := by
    have h1 := pcc_rat_add_lt_add_left hmul (RatQ.mul asrAfter cBreach)
    have hdist : RatQ.eqv
        (RatQ.add (RatQ.mul asrAfter cBreach) (RatQ.mul (RatQ.sub asrBefore asrAfter) cBreach))
        (RatQ.mul (RatQ.add asrAfter (RatQ.sub asrBefore asrAfter)) cBreach) :=
      RatQ.eqv_symm (RatQ.add_mul_eqv asrAfter (RatQ.sub asrBefore asrAfter) cBreach)
    have hcancel : RatQ.eqv (RatQ.add asrAfter (RatQ.sub asrBefore asrAfter)) asrBefore :=
      RatQ.eqv_trans (RatQ.add_comm_eqv asrAfter (RatQ.sub asrBefore asrAfter))
        (pcc_rat_add_sub_cancel_eqv asrBefore asrAfter)
    have hrhs : RatQ.eqv
        (RatQ.add (RatQ.mul asrAfter cBreach) (RatQ.mul (RatQ.sub asrBefore asrAfter) cBreach))
        (RatQ.mul asrBefore cBreach) :=
      RatQ.eqv_trans hdist (RatQ.mul_eqv_mul hcancel (RatQ.eqv_refl cBreach))
    exact pcc_rat_lt_of_eqv_right hrhs h1
  exact ⟨hloss_lt, hasr_lt⟩

/-- Soundness of the executable Tier-2 `evalStackelbergAdmit` guard against Law `P7`. -/
theorem p1_evalStackelbergAdmit_sound (g : StackelbergGame)
    (h : evalStackelbergAdmit g = true) :
    RatQ.lt (stackelbergExpectedLossAfter g) (stackelbergExpectedLossBefore g) ∧
      RatQ.lt g.asrAfter g.asrBefore := by
  unfold evalStackelbergAdmit at h
  have h12 := bool_and_left h
  have h3 := bool_and_right h
  have h1 := bool_and_left h12
  have h2 := bool_and_right h12
  have hc : RatQ.lt RatQ.zero g.cBreach := (RatQ.bltRat_iff _ _).mp h1
  have hci : RatQ.lt RatQ.zero g.cImm := (RatQ.bltRat_iff _ _).mp h2
  have hmul : RatQ.lt g.cImm (RatQ.mul (RatQ.sub g.asrBefore g.asrAfter) g.cBreach) :=
    (RatQ.bltRat_iff _ _).mp h3
  have hgap : RatQ.lt (RatQ.divPos g.cImm g.cBreach hc) (RatQ.sub g.asrBefore g.asrAfter) :=
    (pcc_rat_divPos_lt_iff g.cImm g.cBreach (RatQ.sub g.asrBefore g.asrAfter) hc).mpr hmul
  exact p1_p7_stackelberg_immunization g.asrBefore g.asrAfter g.cBreach g.cImm hc hci hgap

/-- Batch soundness via `ConstellationCore.CertComb.checkAll`. -/
theorem p1_evalStackelbergBatch_sound (gs : List StackelbergGame)
    (h : evalStackelbergBatch gs = true) :
    ∀ g, g ∈ gs →
      RatQ.lt (stackelbergExpectedLossAfter g) (stackelbergExpectedLossBefore g) ∧
        RatQ.lt g.asrAfter g.asrBefore := by
  intro g hmem
  have hg := checkAll_sound evalStackelbergAdmit gs h g hmem
  exact p1_evalStackelbergAdmit_sound g hg

/-- Law `P8`: Any positive adaptive PSSU uplift strictly raises expected breach loss. -/
theorem p1_p8_adaptive_pssu_dominance (pStat deltaPssu loss : RatQ) :
    AdaptivePssuDominanceSpec pStat deltaPssu loss := by
  intro hd hl
  have hadd : RatQ.lt pStat (RatQ.add pStat deltaPssu) := RatQ.lt_add_of_pos_right pStat deltaPssu hd
  exact pcc_rat_mul_lt_mul_of_pos_right hadd hl

/-- Law `P17`: Shared fleet gate (`AF-7`) strictly dominates reactive patching past break-even. -/
theorem p1_p17_fleet_af7_breakeven (nFleet pEsc lPatch cGate : RatQ)
    (hpl : RatQ.lt RatQ.zero (RatQ.mul pEsc lPatch)) :
    FleetBreakevenSpec nFleet pEsc lPatch cGate hpl := by
  intro hgt
  have hmul : RatQ.lt cGate (RatQ.mul nFleet (RatQ.mul pEsc lPatch)) :=
    (pcc_rat_divPos_lt_iff cGate (RatQ.mul pEsc lPatch) nFleet hpl).mp hgt
  exact pcc_rat_sub_pos_of_lt hmul

/-- Soundness of executable `evalFleetBreakeven`. -/
theorem p1_evalFleetBreakeven_sound (f : FleetImmunizationConfig)
    (h : evalFleetBreakeven f = true) :
    RatQ.lt RatQ.zero (RatQ.sub (RatQ.mul f.nFleet (RatQ.mul f.pEsc f.lPatch)) f.cGate) := by
  unfold evalFleetBreakeven at h
  have h12 := bool_and_left h
  have h3 := bool_and_right h
  have hp : RatQ.lt RatQ.zero f.pEsc := (RatQ.bltRat_iff _ _).mp (bool_and_left h12)
  have hl : RatQ.lt RatQ.zero f.lPatch := (RatQ.bltRat_iff _ _).mp (bool_and_right h12)
  have hpl : RatQ.lt RatQ.zero (RatQ.mul f.pEsc f.lPatch) := RatQ.mul_pos hp hl
  have hmul : RatQ.lt f.cGate (RatQ.mul f.nFleet (RatQ.mul f.pEsc f.lPatch)) :=
    (RatQ.bltRat_iff _ _).mp h3
  have hgt : RatQ.lt (RatQ.divPos f.cGate (RatQ.mul f.pEsc f.lPatch) hpl) f.nFleet :=
    (pcc_rat_divPos_lt_iff f.cGate (RatQ.mul f.pEsc f.lPatch) f.nFleet hpl).mpr hmul
  exact p1_p17_fleet_af7_breakeven f.nFleet f.pEsc f.lPatch f.cGate hpl hgt

/-- Law `P18`: Shorter MTTI strictly contracts cumulative fleet exposure integral. -/
theorem p1_p18_mtti_exposure_contraction (lam mttiOld mttiNew : RatQ) :
    MttiExposureSpec lam mttiOld mttiNew := by
  intro hlam hlt
  exact pcc_rat_mul_lt_mul_of_pos_left hlt hlam

/-- Concrete non-vacuity inhabitant for Pillar P1 (`StackelbergGame` + `P7`/`P8`/`P17`/`P18`). -/
def p1WitnessGame : StackelbergGame :=
  { asrBefore := RatQ.mkQ 9 10
    asrAfter := RatQ.mkQ 1 10
    cBreach := RatQ.ofNat 100
    cImm := RatQ.ofNat 10 }

theorem p1_stackelberg_inhabited :
    ∃ g : StackelbergGame,
      evalStackelbergAdmit g = true ∧
        RatQ.lt (stackelbergExpectedLossAfter g) (stackelbergExpectedLossBefore g) ∧
        RatQ.lt g.asrAfter g.asrBefore := by
  refine ⟨p1WitnessGame, by decide, ?_⟩
  exact p1_evalStackelbergAdmit_sound p1WitnessGame (by decide)

end PurpleControlCert.Proofs
