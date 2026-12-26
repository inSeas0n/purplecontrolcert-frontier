import Vendor.ConstellationCoreSingle
import PurpleControlCert.Spec.SecuritySpec
import PurpleControlCert.Core
import PurpleControlCert.Spec.ImmuneEquilibrium

/-!
# PurpleControlCert.Proofs.ImmuneEquilibrium (Pillar P4)

Certifies:
- `P12`: Biological autoimmune-FPR + escape cost strict improvement
- `P5`: Via Negativa (`AF-9`) subsumption conservation
- `P6`: Expand-Contract (`G7`) advisory calibration dominance
- Concrete non-vacuity inhabitant (`p4_immune_inhabited`)
-/

namespace PurpleControlCert.Proofs

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.CertComb
open PurpleControlCert.Spec
open PurpleControlCert.Core

/-- Law `P12`: Strictly lowering FPR without raising escape leak strictly lowers total immune + escape cost. -/
theorem p4_p12_autoimmune_fpr_equilibrium (fprHi fprLo leakHi leakLo cFp cFn : RatQ) :
    ImmuneAutoimmuneCostSpec fprHi fprLo leakHi leakLo cFp cFn := by
  intro hfpr hleak hcfp hcfn
  have hfp_lt : RatQ.lt (RatQ.mul fprLo cFp) (RatQ.mul fprHi cFp) :=
    pcc_rat_mul_lt_mul_of_pos_right hfpr hcfp
  have hfn_le : RatQ.le (RatQ.mul leakLo cFn) (RatQ.mul leakHi cFn) :=
    RatQ.mul_le_mul_of_nonneg_right hleak hcfn
  exact pcc_rat_add_lt_add_of_lt_of_le hfp_lt hfn_le

/-- Soundness of executable `evalImmuneCalibration` (`fprLo <= fprCap` + strict `P12` improvement). -/
theorem p4_evalImmuneCalibration_sound (ip : ImmuneProfile)
    (h : evalImmuneCalibration ip = true) :
    RatQ.le ip.fprLo ip.fprCap ∧
      RatQ.lt (immuneTotalCost ip.fprLo ip.leakLo ip.cFp ip.cFn)
        (immuneTotalCost ip.fprHi ip.leakHi ip.cFp ip.cFn) := by
  unfold evalImmuneCalibration at h
  have h1234 := bool_and_left h
  have h5 := bool_and_right h
  have h123 := bool_and_left h1234
  have h4 := bool_and_right h1234
  have h12 := bool_and_left h123
  have h3 := bool_and_right h123
  have h1 := bool_and_left h12
  have h2 := bool_and_right h12
  have hcap : RatQ.le ip.fprLo ip.fprCap := (RatQ.bleRat_iff _ _).mp h1
  have hfpr : RatQ.lt ip.fprLo ip.fprHi := (RatQ.bltRat_iff _ _).mp h2
  have hleak : RatQ.le ip.leakLo ip.leakHi := (RatQ.bleRat_iff _ _).mp h3
  have hcfp : RatQ.lt RatQ.zero ip.cFp := (RatQ.bltRat_iff _ _).mp h4
  have hcfn : RatQ.le RatQ.zero ip.cFn := (RatQ.bleRat_iff _ _).mp h5
  exact ⟨hcap, p4_p12_autoimmune_fpr_equilibrium ip.fprHi ip.fprLo ip.leakHi ip.leakLo ip.cFp ip.cFn
    hfpr hleak hcfp hcfn⟩

/-- Law `P5`: Via Negativa (`AF-9`) replacing `m >= 2` heuristic gates with one formal invariant cuts total cost and drag. -/
theorem p4_p5_via_negativa_subsumption (m cHeur cFormal pHeur pFormal loss : RatQ) :
    ViaNegativaSubsumptionSpec m cHeur cFormal pHeur pFormal loss := by
  intro _ hdrag hleak hloss
  have hrisk : RatQ.lt (RatQ.mul pFormal loss) (RatQ.mul pHeur loss) :=
    pcc_rat_mul_lt_mul_of_pos_right hleak hloss
  have htot : RatQ.lt (RatQ.add cFormal (RatQ.mul pFormal loss))
      (RatQ.add (RatQ.mul m cHeur) (RatQ.mul pHeur loss)) :=
    pcc_rat_add_lt_add_of_lt_of_le hdrag (RatQ.le_of_lt hrisk)
  exact ⟨htot, hdrag⟩

/-- Law `P6`: Expand-Contract (`G7`) advisory calibration strictly beats premature high-FPR blocking. -/
theorem p4_p6_expand_contract_advisory (fpr0 lDisrupt pBug lLeak : RatQ) :
    ExpandContractAdvisorySpec fpr0 lDisrupt pBug lLeak := by
  intro hlt
  exact pcc_rat_sub_lt_zero_of_lt hlt

/-- Concrete non-vacuity inhabitant for Pillar P4 (`ImmuneProfile` + `ViaNegativaPlan` + `ExpandContractGate`). -/
def p4WitnessImmune : ImmuneProfile :=
  { fprHi := RatQ.mkQ 1 10
    fprLo := RatQ.mkQ 1 100
    leakHi := RatQ.mkQ 1 20
    leakLo := RatQ.mkQ 1 50
    cFp := RatQ.ofNat 40
    cFn := RatQ.ofNat 100
    fprCap := RatQ.mkQ 1 50 }

theorem p4_immune_inhabited :
    ∃ ip : ImmuneProfile,
      evalImmuneCalibration ip = true ∧
        RatQ.le ip.fprLo ip.fprCap ∧
        RatQ.lt (immuneTotalCost ip.fprLo ip.leakLo ip.cFp ip.cFn)
          (immuneTotalCost ip.fprHi ip.leakHi ip.cFp ip.cFn) := by
  refine ⟨p4WitnessImmune, by decide, ?_⟩
  exact p4_evalImmuneCalibration_sound p4WitnessImmune (by decide)

end PurpleControlCert.Proofs
