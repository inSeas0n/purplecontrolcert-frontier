import PurpleControlCert.BugInjection.Mutants.M05.Witness
import PurpleControlCert.BugInjection.Mutants.M05.NonVacuity

/-!
# BugInjection Mutant M05 (Pillar P5 — RSI Control & Law 5D1): Disproof
-/

namespace PurpleControlCert.BugInjection.M05

open PurpleControlCert.Spec

private theorem m05_clean_rejects_witness : m05CleanAdmit m05Witness = false := by decide
private theorem m05_buggy_accepts_witness : m05BuggyAdmit m05Witness = true := by decide

/-- Clean and mutated guards are behaviorally distinct. -/
theorem m05_clean_ne_buggy : m05CleanAdmit ≠ m05BuggyAdmit := by
  intro heq
  have h1 : m05CleanAdmit m05Witness = m05BuggyAdmit m05Witness := congrFun heq m05Witness
  rw [m05_clean_rejects_witness, m05_buggy_accepts_witness] at h1
  exact Bool.noConfusion h1

/-- Disproof: mutated guard `m05BuggyAdmit` fails universal `m05Safety` at `rho = 1`. -/
theorem m05_buggy_not_safe : ¬ (∀ e : CrossFamilyEnsemble, m05BuggyAdmit e = true → m05Safety e) := by
  intro hall
  have hs := hall m05Witness m05_buggy_accepts_witness
  have hnot : ¬ ConstellationCore.RatQ.lt (kEffDen m05Witness.k m05Witness.rhoCross)
      (kEffDen m05Witness.k m05Witness.rhoSame) := by decide
  exact hnot hs

end PurpleControlCert.BugInjection.M05
