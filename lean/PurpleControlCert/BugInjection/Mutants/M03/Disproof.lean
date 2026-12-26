import PurpleControlCert.BugInjection.Mutants.M03.Witness
import PurpleControlCert.BugInjection.Mutants.M03.NonVacuity

/-!
# BugInjection Mutant M03 (Pillar P3 — Galois Coverage): Disproof
-/

namespace PurpleControlCert.BugInjection.M03

open PurpleControlCert.Spec

private theorem m03_clean_rejects_witness : m03CleanAdmit m03Witness = false := by decide
private theorem m03_buggy_accepts_witness : m03BuggyAdmit m03Witness = true := by decide

/-- Clean and mutated guards are behaviorally distinct. -/
theorem m03_clean_ne_buggy : m03CleanAdmit ≠ m03BuggyAdmit := by
  intro heq
  have h1 : m03CleanAdmit m03Witness = m03BuggyAdmit m03Witness := congrFun heq m03Witness
  rw [m03_clean_rejects_witness, m03_buggy_accepts_witness] at h1
  exact Bool.noConfusion h1

/-- Disproof: mutated guard `m03BuggyAdmit` fails universal `m03Safety` at threat `t = 16`. -/
theorem m03_buggy_not_safe : ¬ (∀ cl : GaloisClaim, m03BuggyAdmit cl = true → m03Safety cl) := by
  intro hall
  have hs := hall m03Witness m03_buggy_accepts_witness
  have h16 : galoisAlpha24 ctcmV2Rel m03Witness.controls ⟨16, by decide⟩ = true :=
    hs ⟨16, by decide⟩ rfl
  have hfalse : galoisAlpha24 ctcmV2Rel m03Witness.controls ⟨16, by decide⟩ = false := by decide
  rw [hfalse] at h16
  exact Bool.noConfusion h16

end PurpleControlCert.BugInjection.M03
