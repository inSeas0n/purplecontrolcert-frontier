import PurpleControlCert.BugInjection.Mutants.M01.Witness
import PurpleControlCert.BugInjection.Mutants.M01.NonVacuity

/-!
# BugInjection Mutant M01 (Pillar P1 — Stackelberg): Disproof
-/

namespace PurpleControlCert.BugInjection.M01

open PurpleControlCert.Spec

private theorem m01_clean_rejects_witness : m01CleanAdmit m01Witness = false := by decide
private theorem m01_buggy_accepts_witness : m01BuggyAdmit m01Witness = true := by decide

/-- Clean and mutated guards are behaviorally distinct. -/
theorem m01_clean_ne_buggy : m01CleanAdmit ≠ m01BuggyAdmit := by
  intro heq
  have h1 : m01CleanAdmit m01Witness = m01BuggyAdmit m01Witness := congrFun heq m01Witness
  rw [m01_clean_rejects_witness, m01_buggy_accepts_witness] at h1
  exact Bool.noConfusion h1

/-- Disproof: mutated guard `m01BuggyAdmit` fails universal `m01Safety` at `m01Witness`. -/
theorem m01_buggy_not_safe : ¬ (∀ g : StackelbergGame, m01BuggyAdmit g = true → m01Safety g) := by
  intro hall
  have hs := hall m01Witness m01_buggy_accepts_witness
  have hnot : ¬ ConstellationCore.RatQ.lt m01Witness.asrAfter m01Witness.asrBefore := by decide
  exact hnot hs.2

end PurpleControlCert.BugInjection.M01
