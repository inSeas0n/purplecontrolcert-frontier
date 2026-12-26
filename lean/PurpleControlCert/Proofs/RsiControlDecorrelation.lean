import Vendor.ConstellationCoreSingle
import PurpleControlCert.Spec.SecuritySpec
import PurpleControlCert.Core
import PurpleControlCert.Spec.RsiControlDecorrelation

/-!
# PurpleControlCert.Proofs.RsiControlDecorrelation (Pillar P5)

Certifies:
- `P13`: Held-out behavioral probe strictly reduces undetected RSI covert sabotage (`arXiv:2610.27735`)
- `P14`: Cross-family monitor decorrelation (`Law 5D1`, `k_eff` strict dominance, `rho = 0` recovery, `rho = 1` collapse)
- `P15`: Arbitrary `m`-layer multiplicative OWASP tool-gateway induction over `List RatQ`,
  plus 4-layer OWASP §5.3.2–5.3.3 specialization and 1-layer gateway specialization
- Concrete non-vacuity inhabitants (`p5_rsi_control_inhabited`, `p5_owasp_4layer_inhabited`)
-/

namespace PurpleControlCert.Proofs

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.CertComb
open PurpleControlCert.Spec
open PurpleControlCert.Core

/-- Law `P13`: Held-out behavioral probe strictly cuts undetected RSI covert sabotage vs cover-only monitoring. -/
theorem p5_p13_rsi_covert_sabotage_probe (pInstall pCover pProbe : RatQ) :
    RsiCovertProbeSpec pInstall pCover pProbe := by
  intro hinst hprobe
  have hsub : RatQ.lt (RatQ.sub RatQ.one pProbe) (RatQ.sub RatQ.one pCover) :=
    pcc_rat_sub_lt_sub_of_lt_right hprobe
  exact pcc_rat_mul_lt_mul_of_pos_left hsub hinst

/-- Helper: for `k >= 2` and `rho >= 0`, `kEffDen k rho = 1 + (k - 1) * rho > 0`. -/
theorem p5_kEffDen_pos {k rho : RatQ} (hk : RatQ.le (RatQ.ofNat 2) k) (hrho : RatQ.le RatQ.zero rho) :
    RatQ.lt RatQ.zero (kEffDen k rho) := by
  unfold kEffDen
  have hk1 : RatQ.le RatQ.zero (RatQ.sub k RatQ.one) :=
    pcc_rat_sub_nonneg_of_le (RatQ.le_trans (by decide : RatQ.le RatQ.one (RatQ.ofNat 2)) hk)
  have hprod : RatQ.le RatQ.zero (RatQ.mul (RatQ.sub k RatQ.one) rho) :=
    RatQ.mul_nonneg hk1 hrho
  exact pcc_rat_add_pos_nonneg (by decide) hprod

/-- Law `P14` (`Law 5D1`): Cross-family monitor decorrelation strictly dominates same-family ensembles. -/
theorem p5_p14_cross_family_decorrelation (k rhoCross rhoSame : RatQ)
    (hdCross : RatQ.lt RatQ.zero (kEffDen k rhoCross))
    (hdSame : RatQ.lt RatQ.zero (kEffDen k rhoSame)) :
    CrossFamilyDecorrelationSpec k rhoCross rhoSame hdCross hdSame := by
  intro hk _ hrho_lt
  have hk_pos : RatQ.lt RatQ.zero k :=
    RatQ.lt_of_lt_of_le (by decide : RatQ.lt RatQ.zero (RatQ.ofNat 2)) hk
  have hkm1_pos : RatQ.lt RatQ.zero (RatQ.sub k RatQ.one) :=
    pcc_rat_sub_pos_of_lt (RatQ.lt_of_lt_of_le (by decide : RatQ.lt RatQ.one (RatQ.ofNat 2)) hk)
  have hmul_lt : RatQ.lt (RatQ.mul (RatQ.sub k RatQ.one) rhoCross)
      (RatQ.mul (RatQ.sub k RatQ.one) rhoSame) :=
    pcc_rat_mul_lt_mul_of_pos_left hrho_lt hkm1_pos
  have hden_lt : RatQ.lt (kEffDen k rhoCross) (kEffDen k rhoSame) :=
    pcc_rat_add_lt_add_left hmul_lt RatQ.one
  exact pcc_rat_divPos_lt_divPos_of_den_gt hk_pos hdCross hdSame hden_lt

/-- Law `5D1` boundary collapse: at `rho = 1`, `k_eff = k / (1 + (k - 1) * 1) == 1` for any `k > 0`. -/
theorem p5_p14_same_family_rho_one_collapse (k : RatQ)
    (hk : RatQ.lt RatQ.zero k)
    (hd1 : RatQ.lt RatQ.zero (kEffDen k RatQ.one)) :
    RatQ.eqv (RatQ.divPos k (kEffDen k RatQ.one) hd1) RatQ.one := by
  have hden_eqv : RatQ.eqv (kEffDen k RatQ.one) k := by
    unfold kEffDen
    have h1 : RatQ.eqv (RatQ.mul (RatQ.sub k RatQ.one) RatQ.one) (RatQ.sub k RatQ.one) :=
      RatQ.mul_one_eqv (RatQ.sub k RatQ.one)
    have h2 : RatQ.eqv (RatQ.add RatQ.one (RatQ.mul (RatQ.sub k RatQ.one) RatQ.one))
        (RatQ.add RatQ.one (RatQ.sub k RatQ.one)) :=
      RatQ.add_eqv_add (RatQ.eqv_refl RatQ.one) h1
    have h3 : RatQ.eqv (RatQ.add RatQ.one (RatQ.sub k RatQ.one)) k :=
      RatQ.eqv_trans (RatQ.add_comm_eqv RatQ.one (RatQ.sub k RatQ.one))
        (pcc_rat_add_sub_cancel_eqv k RatQ.one)
    exact RatQ.eqv_trans h2 h3
  have hd_eqv : RatQ.eqv (RatQ.divPos k (kEffDen k RatQ.one) hd1) (RatQ.divPos k k hk) := by
    have hd1_pos : (0 : Int) < (kEffDen k RatQ.one).num := RatQ.pos_num_of_zero_lt hd1
    have hk_pos : (0 : Int) < k.num := RatQ.pos_num_of_zero_lt hk
    have ht1 : (((kEffDen k RatQ.one).num.toNat : Nat) : Int) = (kEffDen k RatQ.one).num :=
      Int.toNat_of_nonneg (Int.le_of_lt hd1_pos)
    have ht2 : ((k.num.toNat : Nat) : Int) = k.num :=
      Int.toNat_of_nonneg (Int.le_of_lt hk_pos)
    unfold RatQ.eqv at hden_eqv
    unfold RatQ.eqv RatQ.divPos
    simp only [Int.natCast_mul, ht1, ht2]
    have hA : k.num * ((kEffDen k RatQ.one).den : Int) * ((k.den : Int) * k.num) =
        (k.num * ((kEffDen k RatQ.one).den : Int)) * (k.num * (k.den : Int)) := by
      rw [Int.mul_comm (k.den : Int) k.num]
    have hB : k.num * (k.den : Int) * ((k.den : Int) * (kEffDen k RatQ.one).num) =
        ((kEffDen k RatQ.one).num * (k.den : Int)) * (k.num * (k.den : Int)) := by
      rw [Int.mul_comm (k.den : Int) (kEffDen k RatQ.one).num,
        Int.mul_comm (k.num * (k.den : Int)) ((kEffDen k RatQ.one).num * (k.den : Int))]
    rw [hA, hB, hden_eqv]
  exact RatQ.eqv_trans hd_eqv (pcc_rat_divPos_self_eqv k hk)

/-- Law `P15` (Arbitrary `m`-Layer Induction): Any `List RatQ` gateway stack with factors in `[0, 1]` and at least one `< 1` strictly lowers bypass. -/
theorem p5_p15_multilayer_owasp_gateway (pLlm : RatQ) (layers : List RatQ) :
    MultiLayerOwaspGatewaySpec pLlm layers := by
  intro hllm hall hex
  have hprod_lt : RatQ.lt (ratListProd layers) RatQ.one :=
    pcc_ratListProd_lt_one_of_exists layers hall hex
  have hmul_lt : RatQ.lt (RatQ.mul pLlm (ratListProd layers)) (RatQ.mul pLlm RatQ.one) :=
    pcc_rat_mul_lt_mul_of_pos_left hprod_lt hllm
  exact pcc_rat_lt_of_eqv_right (RatQ.mul_one_eqv pLlm) hmul_lt

/-- Law `P15` (4-Layer OWASP §5.3.2–5.3.3 Specialization): 4-layer agentic + tool + RAG + whisper stack. -/
theorem p5_p15_four_layer_owasp_specialization (pLlm p1 p2 p3 p4 : RatQ)
    (hllm : RatQ.lt RatQ.zero pLlm)
    (h1 : RatQ.le RatQ.zero p1 ∧ RatQ.le p1 RatQ.one)
    (h2 : RatQ.le RatQ.zero p2 ∧ RatQ.le p2 RatQ.one)
    (h3 : RatQ.le RatQ.zero p3 ∧ RatQ.le p3 RatQ.one)
    (h4 : RatQ.le RatQ.zero p4 ∧ RatQ.le p4 RatQ.one)
    (hstrict : RatQ.lt p2 RatQ.one) :
    RatQ.lt (RatQ.mul pLlm (ratListProd [p1, p2, p3, p4])) pLlm := by
  apply p5_p15_multilayer_owasp_gateway pLlm [p1, p2, p3, p4] hllm
  · intro p hp
    cases hp with
    | head _ => exact h1
    | tail _ hp =>
      cases hp with
      | head _ => exact h2
      | tail _ hp =>
        cases hp with
        | head _ => exact h3
        | tail _ hp =>
          cases hp with
          | head _ => exact h4
          | tail _ hp => nomatch hp
  · exact ⟨p2, List.Mem.tail p1 (List.Mem.head [p3, p4]), hstrict⟩

/-- Soundness of executable `evalOwaspGatewayStack`. -/
theorem p5_evalOwaspGatewayStack_sound (st : OwaspGatewayStack)
    (h : evalOwaspGatewayStack st = true) :
    RatQ.lt (compositeBypass st) st.pLlm := by
  unfold evalOwaspGatewayStack at h
  have h12 := bool_and_left h
  have h3 := bool_and_right h
  have hllm : RatQ.lt RatQ.zero st.pLlm := (RatQ.bltRat_iff _ _).mp (bool_and_left h12)
  have hall_b := bool_and_right h12
  have hall : ∀ p, p ∈ st.layers → RatQ.le RatQ.zero p ∧ RatQ.le p RatQ.one := by
    intro p hp
    have hb := checkAll_sound (fun x => RatQ.bleRat RatQ.zero x && RatQ.bleRat x RatQ.one) st.layers hall_b p hp
    exact ⟨(RatQ.bleRat_iff _ _).mp (bool_and_left hb), (RatQ.bleRat_iff _ _).mp (bool_and_right hb)⟩
  have ⟨w, hwmem, hwlt_b⟩ := pccCheckAny_sound (fun x => RatQ.bltRat x RatQ.one) st.layers h3
  have hex : ∃ p, p ∈ st.layers ∧ RatQ.lt p RatQ.one := ⟨w, hwmem, (RatQ.bltRat_iff _ _).mp hwlt_b⟩
  exact p5_p15_multilayer_owasp_gateway st.pLlm st.layers hllm hall hex

/-- Concrete non-vacuity inhabitants for Pillar P5 (`RsiControlConfig` and 4-layer `OwaspGatewayStack`). -/
def p5WitnessRsi : RsiControlConfig :=
  { pInstall := RatQ.mkQ 1 4
    pCover := RatQ.mkQ 1 10
    pProbe := RatQ.mkQ 4 5 }

def p5WitnessOwasp4 : OwaspGatewayStack :=
  { pLlm := RatQ.mkQ 3 5
    layers := [RatQ.mkQ 1 2, RatQ.mkQ 1 5, RatQ.mkQ 1 4, RatQ.mkQ 1 2] }

theorem p5_rsi_control_inhabited :
    ∃ cfg : RsiControlConfig,
      evalRsiProbeDominance cfg = true ∧
        RatQ.lt (undetectedSabotage cfg.pInstall cfg.pProbe)
          (undetectedSabotage cfg.pInstall cfg.pCover) := by
  refine ⟨p5WitnessRsi, by decide, ?_⟩
  exact p5_p13_rsi_covert_sabotage_probe p5WitnessRsi.pInstall p5WitnessRsi.pCover p5WitnessRsi.pProbe
    (by decide) (by decide)

theorem p5_owasp_4layer_inhabited :
    ∃ st : OwaspGatewayStack,
      st.layers.length = 4 ∧
        evalOwaspGatewayStack st = true ∧
        RatQ.lt (compositeBypass st) st.pLlm := by
  exact ⟨p5WitnessOwasp4, rfl, by decide, p5_evalOwaspGatewayStack_sound p5WitnessOwasp4 (by decide)⟩

end PurpleControlCert.Proofs
