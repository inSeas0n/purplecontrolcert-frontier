import Vendor.ConstellationCoreSingle
import PurpleControlCert.Spec.SecuritySpec
import PurpleControlCert.Core
import PurpleControlCert.Spec.GaloisCoverage

/-!
# PurpleControlCert.Proofs.GaloisCoverage (Pillar P3)

Certifies:
- Exact finite-lattice Galois connection (`galoisAlpha24` ⊣ `galoisGamma24`) over the
  24-threat `CTCM-v2` lattice (`Fin 24 → Bool`)
- Monotonicity of `alpha` and `gamma`, extensive unit, reductive counit
- Idempotent closure laws (`gamma (alpha (gamma T)) = gamma T` and `alpha (gamma (alpha C)) = alpha C`)
- Exact `ConstellationCore.FinSum.finSum 24` surface conservation and strict monotone
  residual attack-surface contraction
- Rational Law `P11` residual surface contraction
- Concrete 24-threat `CTCM-v2` non-vacuity inhabitant (`p3_ctcm24_inhabited`)
-/

namespace PurpleControlCert.Proofs

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.FinSum
open ConstellationCore.CertComb
open PurpleControlCert.Spec
open PurpleControlCert.Core

/-- Helper: `(!a || b) = true` iff `a = true → b = true`. -/
private theorem bool_imp_iff (a b : Bool) : (!a || b) = true ↔ (a = true → b = true) := by
  cases a <;> cases b <;> decide

/-- Soundness and completeness of `maskLe24Bool`. -/
theorem p3_maskLe24Bool_iff (a b : Fin 24 → Bool) :
    maskLe24Bool a b = true ↔ maskLe24 a b := by
  unfold maskLe24Bool maskLe24
  rw [pccAllFin_eq_true_iff]
  constructor
  · intro h i hai
    exact (bool_imp_iff (a i) (b i)).mp (h i) hai
  · intro h i
    exact (bool_imp_iff (a i) (b i)).mpr (h i)

/-- Exact 24-threat Galois adjunction: `alpha(C) ≤ T ↔ C ≤ gamma(T)` for ANY relation `rel`. -/
theorem p3_ctcm24_galois_adjunction (rel : Fin 24 → Fin 24 → Bool)
    (C : ControlMask24) (T : ThreatMask24) :
    maskLe24 (galoisAlpha24 rel C) T ↔ maskLe24 C (galoisGamma24 rel T) := by
  unfold maskLe24 galoisAlpha24 galoisGamma24
  constructor
  · intro h c hCc
    rw [pccAllFin_eq_true_iff]
    intro t
    apply (bool_imp_iff (rel c t) (T t)).mpr
    intro hrel
    apply h t
    rw [pccAnyFin_eq_true_iff]
    exact ⟨c, by rw [hCc, hrel]; rfl⟩
  · intro h t ht
    rw [pccAnyFin_eq_true_iff] at ht
    have ⟨c, hcr⟩ := ht
    have hCc : C c = true := bool_and_left hcr
    have hrel : rel c t = true := bool_and_right hcr
    have hgc : pccAllFin 24 (fun t' => !rel c t' || T t') = true := h c hCc
    have hgt : (!rel c t || T t) = true := (pccAllFin_eq_true_iff 24 _).mp hgc t
    exact (bool_imp_iff (rel c t) (T t)).mp hgt hrel

/-- Monotonicity of lower adjoint `galoisAlpha24`. -/
theorem p3_ctcm24_alpha_mono (rel : Fin 24 → Fin 24 → Bool)
    {C1 C2 : ControlMask24} (h : maskLe24 C1 C2) :
    maskLe24 (galoisAlpha24 rel C1) (galoisAlpha24 rel C2) := by
  intro t ht
  unfold galoisAlpha24 at ht ⊢
  rw [pccAnyFin_eq_true_iff] at ht ⊢
  have ⟨c, hcr⟩ := ht
  exact ⟨c, by rw [h c (bool_and_left hcr), bool_and_right hcr]; rfl⟩

/-- Monotonicity of upper adjoint `galoisGamma24`. -/
theorem p3_ctcm24_gamma_mono (rel : Fin 24 → Fin 24 → Bool)
    {T1 T2 : ThreatMask24} (h : maskLe24 T1 T2) :
    maskLe24 (galoisGamma24 rel T1) (galoisGamma24 rel T2) := by
  intro c hc
  unfold galoisGamma24 at hc ⊢
  rw [pccAllFin_eq_true_iff] at hc ⊢
  intro t
  apply (bool_imp_iff (rel c t) (T2 t)).mpr
  intro hrel
  exact h t ((bool_imp_iff (rel c t) (T1 t)).mp (hc t) hrel)

/-- Extensive unit: `C ≤ gamma (alpha C)`. -/
theorem p3_ctcm24_unit (rel : Fin 24 → Fin 24 → Bool) (C : ControlMask24) :
    maskLe24 C (galoisGamma24 rel (galoisAlpha24 rel C)) :=
  (p3_ctcm24_galois_adjunction rel C (galoisAlpha24 rel C)).mp (fun _ h => h)

/-- Reductive counit: `alpha (gamma T) ≤ T`. -/
theorem p3_ctcm24_counit (rel : Fin 24 → Fin 24 → Bool) (T : ThreatMask24) :
    maskLe24 (galoisAlpha24 rel (galoisGamma24 rel T)) T :=
  (p3_ctcm24_galois_adjunction rel (galoisGamma24 rel T) T).mpr (fun _ h => h)

/-- Idempotent closure (pointwise): `gamma (alpha (gamma T)) c = gamma T c`. -/
theorem p3_ctcm24_gamma_alpha_gamma_eq (rel : Fin 24 → Fin 24 → Bool) (T : ThreatMask24)
    (c : Fin 24) :
    galoisGamma24 rel (galoisAlpha24 rel (galoisGamma24 rel T)) c = galoisGamma24 rel T c := by
  have h1 : maskLe24 (galoisGamma24 rel T) (galoisGamma24 rel (galoisAlpha24 rel (galoisGamma24 rel T))) :=
    p3_ctcm24_unit rel (galoisGamma24 rel T)
  have h2 : maskLe24 (galoisGamma24 rel (galoisAlpha24 rel (galoisGamma24 rel T))) (galoisGamma24 rel T) :=
    p3_ctcm24_gamma_mono rel (p3_ctcm24_counit rel T)
  cases hL : galoisGamma24 rel (galoisAlpha24 rel (galoisGamma24 rel T)) c with
  | true =>
    have hR : galoisGamma24 rel T c = true := h2 c hL
    rw [hR]
  | false =>
    cases hR : galoisGamma24 rel T c with
    | false => rfl
    | true =>
      have hbad : galoisGamma24 rel (galoisAlpha24 rel (galoisGamma24 rel T)) c = true := h1 c hR
      rw [hL] at hbad
      exact Bool.noConfusion hbad

/-- Dual idempotent closure (pointwise): `alpha (gamma (alpha C)) t = alpha C t`. -/
theorem p3_ctcm24_alpha_gamma_alpha_eq (rel : Fin 24 → Fin 24 → Bool) (C : ControlMask24)
    (t : Fin 24) :
    galoisAlpha24 rel (galoisGamma24 rel (galoisAlpha24 rel C)) t = galoisAlpha24 rel C t := by
  have h1 : maskLe24 (galoisAlpha24 rel (galoisGamma24 rel (galoisAlpha24 rel C))) (galoisAlpha24 rel C) :=
    p3_ctcm24_counit rel (galoisAlpha24 rel C)
  have h2 : maskLe24 (galoisAlpha24 rel C) (galoisAlpha24 rel (galoisGamma24 rel (galoisAlpha24 rel C))) :=
    p3_ctcm24_alpha_mono rel (p3_ctcm24_unit rel C)
  cases hL : galoisAlpha24 rel (galoisGamma24 rel (galoisAlpha24 rel C)) t with
  | true =>
    have hR : galoisAlpha24 rel C t = true := h1 t hL
    rw [hR]
  | false =>
    cases hR : galoisAlpha24 rel C t with
    | false => rfl
    | true =>
      have hbad : galoisAlpha24 rel (galoisGamma24 rel (galoisAlpha24 rel C)) t = true := h2 t hR
      rw [hL] at hbad
      exact Bool.noConfusion hbad

/-- Exact `FinSum` conservation: `coveredSurface24 + residualSurface24 = totalSurface24`. -/
theorem p3_ctcm24_surface_conservation (weights : Fin 24 → Int) (cov : ThreatMask24) :
    coveredSurface24 weights cov + residualSurface24 weights cov = totalSurface24 weights := by
  unfold coveredSurface24 residualSurface24 totalSurface24
  rw [← finSum_add]
  apply finSum_congr
  intro t
  cases cov t with
  | true => exact Int.add_zero (weights t)
  | false => exact Int.zero_add (weights t)

/-- `FinSum` residual attack-surface non-negativity and strict contraction. -/
theorem p3_ctcm24_residual_contraction (weights : Fin 24 → Int) (covOld covNew : ThreatMask24)
    (hw : ∀ t : Fin 24, (0 : Int) ≤ weights t)
    (hmono : maskLe24 covOld covNew)
    (hnew : ∃ t0 : Fin 24, covOld t0 = false ∧ covNew t0 = true ∧ (0 : Int) < weights t0) :
    residualSurface24 weights covNew < residualSurface24 weights covOld ∧
      (0 : Int) ≤ residualSurface24 weights covNew := by
  unfold residualSurface24
  have hpt_le : ∀ t : Fin 24,
      (if covNew t then (0 : Int) else weights t) ≤ (if covOld t then (0 : Int) else weights t) := by
    intro t
    cases ho : covOld t with
    | true =>
      have hn : covNew t = true := hmono t ho
      rw [hn]
      exact Int.le_refl 0
    | false =>
      cases covNew t with
      | true => exact hw t
      | false => exact Int.le_refl (weights t)
  have ⟨t0, ho0, hn0, hw0⟩ := hnew
  have hpt_lt : ∃ t0 : Fin 24,
      (if covNew t0 then (0 : Int) else weights t0) < (if covOld t0 then (0 : Int) else weights t0) :=
    ⟨t0, by rw [ho0, hn0]; exact hw0⟩
  have hlt := pcc_finSum_lt_of_pointwise_strict hpt_le hpt_lt
  have hnn : (0 : Int) ≤ finSum 24 (fun t => if covNew t then 0 else weights t) := by
    apply finSum_nonneg
    intro t
    cases covNew t with
    | true => exact Int.le_refl 0
    | false => exact hw t
  exact ⟨hlt, hnn⟩

/-- Tier-1 `GaloisThreatClosureSpec` theorem for any 24-threat coverage relation `rel`. -/
theorem p3_galois_threat_closure_spec (rel : Fin 24 → Fin 24 → Bool)
    (weights : Fin 24 → Int) (covOld covNew : ThreatMask24) :
    GaloisThreatClosureSpec (galoisAlpha24 rel) (galoisGamma24 rel) weights covOld covNew :=
  ⟨fun C T => p3_ctcm24_galois_adjunction rel C T,
   fun hw hmono hnew => p3_ctcm24_residual_contraction weights covOld covNew hw hmono hnew⟩

/-- Law `P11` (Rational): Adding positive covered threat measure strictly & non-negatively contracts residual surface. -/
theorem p3_p11_galois_residual_contraction (uTotal cOld cAdded : RatQ)
    (hadd : RatQ.lt RatQ.zero cAdded)
    (hbound : RatQ.le (RatQ.add cOld cAdded) uTotal) :
    RatQ.lt (RatQ.sub uTotal (RatQ.add cOld cAdded)) (RatQ.sub uTotal cOld) ∧
      RatQ.le RatQ.zero (RatQ.sub uTotal (RatQ.add cOld cAdded)) := by
  have hlt_cov : RatQ.lt cOld (RatQ.add cOld cAdded) := RatQ.lt_add_of_pos_right cOld cAdded hadd
  exact ⟨pcc_rat_sub_lt_sub_of_lt_right hlt_cov, pcc_rat_sub_nonneg_of_le hbound⟩

/-- Concrete 24-threat `CTCM-v2` non-vacuity inhabitant (`p3_ctcm24_inhabited`). -/
def p3WitnessWeights : Fin 24 → Int := fun _ => 1
def p3WitnessControlsOld : ControlMask24 := natMaskToFin24 0x00FFFF
def p3WitnessControlsNew : ControlMask24 := natMaskToFin24 0xFFFFFF

theorem p3_ctcm24_inhabited :
    evalGaloisClosureAdmit ctcmV2Rel p3WitnessControlsNew (fun _ => true) = true ∧
      residualSurface24 p3WitnessWeights (galoisAlpha24 ctcmV2Rel p3WitnessControlsNew) <
        residualSurface24 p3WitnessWeights (galoisAlpha24 ctcmV2Rel p3WitnessControlsOld) ∧
      (0 : Int) ≤ residualSurface24 p3WitnessWeights (galoisAlpha24 ctcmV2Rel p3WitnessControlsNew) := by
  refine ⟨by decide, ?_⟩
  have hmono : maskLe24 (galoisAlpha24 ctcmV2Rel p3WitnessControlsOld)
      (galoisAlpha24 ctcmV2Rel p3WitnessControlsNew) :=
    (p3_maskLe24Bool_iff _ _).mp (by decide)
  have hnew : ∃ t0 : Fin 24,
      galoisAlpha24 ctcmV2Rel p3WitnessControlsOld t0 = false ∧
      galoisAlpha24 ctcmV2Rel p3WitnessControlsNew t0 = true ∧
      (0 : Int) < p3WitnessWeights t0 :=
    ⟨⟨16, by decide⟩, by decide, by decide, by decide⟩
  exact p3_ctcm24_residual_contraction p3WitnessWeights _ _
    (fun _ => (by decide : (0 : Int) ≤ 1)) hmono hnew

end PurpleControlCert.Proofs
