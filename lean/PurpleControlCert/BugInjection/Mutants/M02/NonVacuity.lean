import PurpleControlCert.Proofs.AnytimeCalibration
import PurpleControlCert.BugInjection.Mutants.M02.Witness

/-!
# BugInjection Mutant M02 (Pillar P2 — Calibration): NonVacuity
-/

namespace PurpleControlCert.BugInjection.M02

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.CertComb
open PurpleControlCert.Spec
open PurpleControlCert.Core

/-- Universal soundness of clean guard `m02CleanAdmit`. -/
theorem m02_clean_safe_universal : ∀ cp : ConfusionProfile, m02CleanAdmit cp = true → m02Safety cp := by
  intro cp h
  unfold m02CleanAdmit evalTwoSidedTnrLift at h
  have h12345 := bool_and_left h
  have h1234 := bool_and_left h12345
  have h5 := bool_and_right h12345
  have h123 := bool_and_left h1234
  have h4 := bool_and_right h1234
  have h12 := bool_and_left h123
  have h1 := bool_and_left h12
  have h2 := bool_and_right h12
  have hpi1 : RatQ.lt cp.pi RatQ.one := (RatQ.bltRat_iff _ _).mp h2
  have htnrPos : RatQ.lt RatQ.zero cp.tnrGood := (RatQ.bltRat_iff _ _).mp h4
  have htnrLt : RatQ.lt cp.tnrBad cp.tnrGood := (RatQ.bltRat_iff _ _).mp h5
  have _ : RatQ.lt RatQ.zero cp.pi := (RatQ.bltRat_iff _ _).mp h1
  have h1mpi : RatQ.lt RatQ.zero (RatQ.sub RatQ.one cp.pi) := pcc_rat_sub_pos_of_lt hpi1
  have hsub : RatQ.lt (RatQ.sub RatQ.one cp.tnrGood) (RatQ.sub RatQ.one cp.tnrBad) :=
    pcc_rat_sub_lt_sub_of_lt_right htnrLt
  have hfp : RatQ.lt
      (RatQ.mul (RatQ.sub RatQ.one cp.pi) (RatQ.sub RatQ.one cp.tnrGood))
      (RatQ.mul (RatQ.sub RatQ.one cp.pi) (RatQ.sub RatQ.one cp.tnrBad)) :=
    pcc_rat_mul_lt_mul_of_pos_left hsub h1mpi
  exact ⟨htnrPos, htnrLt, pcc_rat_add_lt_add_left hfp (RatQ.mul cp.pi cp.tpr)⟩

/-- Concrete non-vacuity: `m02CleanAdmit` genuinely accepts valid two-sided profiles. -/
theorem m02_non_vacuous : m02CleanAdmit m02ValidSample = true ∧ m02Safety m02ValidSample :=
  ⟨by decide, m02_clean_safe_universal m02ValidSample (by decide)⟩

end PurpleControlCert.BugInjection.M02
