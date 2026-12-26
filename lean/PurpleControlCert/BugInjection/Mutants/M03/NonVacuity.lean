import PurpleControlCert.Proofs.GaloisCoverage
import PurpleControlCert.BugInjection.Mutants.M03.Witness

/-!
# BugInjection Mutant M03 (Pillar P3 — Galois Coverage): NonVacuity
-/

namespace PurpleControlCert.BugInjection.M03

open PurpleControlCert.Spec
open PurpleControlCert.Proofs

/-- Universal soundness of clean guard `m03CleanAdmit`. -/
theorem m03_clean_safe_universal : ∀ cl : GaloisClaim, m03CleanAdmit cl = true → m03Safety cl :=
  fun cl h => (p3_maskLe24Bool_iff cl.required (galoisAlpha24 ctcmV2Rel cl.controls)).mp h

/-- Concrete non-vacuity: `m03CleanAdmit` genuinely accepts full 24-threat coverage. -/
theorem m03_non_vacuous : m03CleanAdmit m03ValidSample = true ∧ m03Safety m03ValidSample :=
  ⟨by decide, m03_clean_safe_universal m03ValidSample (by decide)⟩

end PurpleControlCert.BugInjection.M03
