import PurpleControlCert.BugInjection.Mutants.M04.Witness
import PurpleControlCert.BugInjection.Mutants.M04.NonVacuity

/-!
# BugInjection Mutant M04 (Pillar P4 — Immune Equilibrium): Disproof
-/

namespace PurpleControlCert.BugInjection.M04

open PurpleControlCert.Spec

private theorem m04_clean_rejects_witness : m04CleanAdmit m04Witness = false := by decide
private theorem m04_buggy_accepts_witness : m04BuggyAdmit m04Witness = true := by decide

/-- Clean and mutated guards are behaviorally distinct. -/
theorem m04_clean_ne_buggy : m04CleanAdmit ≠ m04BuggyAdmit := by
  intro heq
  have h1 : m04CleanAdmit m04Witness = m04BuggyAdmit m04Witness := congrFun heq m04Witness
  rw [m04_clean_rejects_witness, m04_buggy_accepts_witness] at h1
  exact Bool.noConfusion h1

/-- Disproof: mutated guard `m04BuggyAdmit` fails universal `m04Safety` at `m04Witness`. -/
theorem m04_buggy_not_safe : ¬ (∀ ip : ImmuneProfile, m04BuggyAdmit ip = true → m04Safety ip) := by
  intro hall
  have hs := hall m04Witness m04_buggy_accepts_witness
  have hnot : ¬ ConstellationCore.RatQ.le m04Witness.fprLo m04Witness.fprCap := by decide
  exact hnot hs.1

end PurpleControlCert.BugInjection.M04
