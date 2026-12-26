import PurpleControlCert.Proofs.ImmuneEquilibrium
import PurpleControlCert.BugInjection.Mutants.M04.Witness

/-!
# BugInjection Mutant M04 (Pillar P4 — Immune Equilibrium): NonVacuity
-/

namespace PurpleControlCert.BugInjection.M04

open PurpleControlCert.Spec
open PurpleControlCert.Proofs

/-- Universal soundness of clean guard `m04CleanAdmit`. -/
theorem m04_clean_safe_universal : ∀ ip : ImmuneProfile, m04CleanAdmit ip = true → m04Safety ip :=
  fun ip h => p4_evalImmuneCalibration_sound ip h

/-- Concrete non-vacuity: `m04CleanAdmit` genuinely accepts compliant immune profiles. -/
theorem m04_non_vacuous : m04CleanAdmit m04ValidSample = true ∧ m04Safety m04ValidSample :=
  ⟨by decide, m04_clean_safe_universal m04ValidSample (by decide)⟩

end PurpleControlCert.BugInjection.M04
