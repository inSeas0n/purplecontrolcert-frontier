import PurpleControlCert.Proofs.StackelbergAdaptive
import PurpleControlCert.BugInjection.Mutants.M01.Witness

/-!
# BugInjection Mutant M01 (Pillar P1 — Stackelberg): NonVacuity
-/

namespace PurpleControlCert.BugInjection.M01

open PurpleControlCert.Spec
open PurpleControlCert.Proofs

/-- Universal soundness of clean guard `m01CleanAdmit`. -/
theorem m01_clean_safe_universal : ∀ g : StackelbergGame, m01CleanAdmit g = true → m01Safety g :=
  fun g h => p1_evalStackelbergAdmit_sound g h

/-- Concrete non-vacuity: `m01CleanAdmit` genuinely accepts valid proposals. -/
theorem m01_non_vacuous : m01CleanAdmit m01ValidSample = true ∧ m01Safety m01ValidSample :=
  ⟨by decide, m01_clean_safe_universal m01ValidSample (by decide)⟩

end PurpleControlCert.BugInjection.M01
