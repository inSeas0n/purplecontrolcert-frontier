import PurpleControlCert.Proofs.RsiControlDecorrelation
import PurpleControlCert.BugInjection.Mutants.M05.Witness

/-!
# BugInjection Mutant M05 (Pillar P5 — RSI Control & Law 5D1): NonVacuity
-/

namespace PurpleControlCert.BugInjection.M05

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.CertComb
open PurpleControlCert.Spec
open PurpleControlCert.Core

/-- Universal soundness of clean guard `m05CleanAdmit`. -/
theorem m05_clean_safe_universal : ∀ e : CrossFamilyEnsemble, m05CleanAdmit e = true → m05Safety e := by
  intro e h
  unfold m05CleanAdmit evalCrossFamilyDecorrelation at h
  have h123 := bool_and_left h
  have h12 := bool_and_left h123
  have h3 := bool_and_right h123
  have h1 := bool_and_left h12
  have hk : RatQ.le (RatQ.ofNat 2) e.k := (RatQ.bleRat_iff _ _).mp h1
  have hrho : RatQ.lt e.rhoCross e.rhoSame := (RatQ.bltRat_iff _ _).mp h3
  have hkm1 : RatQ.lt RatQ.zero (RatQ.sub e.k RatQ.one) :=
    pcc_rat_sub_pos_of_lt (RatQ.lt_of_lt_of_le (by decide : RatQ.lt RatQ.one (RatQ.ofNat 2)) hk)
  have hmul : RatQ.lt (RatQ.mul (RatQ.sub e.k RatQ.one) e.rhoCross)
      (RatQ.mul (RatQ.sub e.k RatQ.one) e.rhoSame) :=
    pcc_rat_mul_lt_mul_of_pos_left hrho hkm1
  exact pcc_rat_add_lt_add_left hmul RatQ.one

/-- Concrete non-vacuity: `m05CleanAdmit` genuinely accepts decorrelated ensembles. -/
theorem m05_non_vacuous : m05CleanAdmit m05ValidSample = true ∧ m05Safety m05ValidSample :=
  ⟨by decide, m05_clean_safe_universal m05ValidSample (by decide)⟩

end PurpleControlCert.BugInjection.M05
