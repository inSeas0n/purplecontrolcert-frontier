import PurpleControlCert.BugInjection.Mutants.M02.Witness
import PurpleControlCert.BugInjection.Mutants.M02.NonVacuity

/-!
# BugInjection Mutant M02 (Pillar P2 — Calibration): Disproof
-/

namespace PurpleControlCert.BugInjection.M02

open PurpleControlCert.Spec

private theorem m02_clean_rejects_witness : m02CleanAdmit m02Witness = false := by decide
private theorem m02_buggy_accepts_witness : m02BuggyAdmit m02Witness = true := by decide

/-- Clean and mutated guards are behaviorally distinct. -/
theorem m02_clean_ne_buggy : m02CleanAdmit ≠ m02BuggyAdmit := by
  intro heq
  have h1 : m02CleanAdmit m02Witness = m02BuggyAdmit m02Witness := congrFun heq m02Witness
  rw [m02_clean_rejects_witness, m02_buggy_accepts_witness] at h1
  exact Bool.noConfusion h1

/-- Disproof: mutated guard `m02BuggyAdmit` fails universal `m02Safety` at `m02Witness` (`TNR = 0`). -/
theorem m02_buggy_not_safe : ¬ (∀ cp : ConfusionProfile, m02BuggyAdmit cp = true → m02Safety cp) := by
  intro hall
  have hs := hall m02Witness m02_buggy_accepts_witness
  have hnot : ¬ ConstellationCore.RatQ.lt ConstellationCore.RatQ.zero m02Witness.tnrGood := by decide
  exact hnot hs.1

end PurpleControlCert.BugInjection.M02
