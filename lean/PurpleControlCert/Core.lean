import Vendor.ConstellationCoreSingle
import PurpleControlCert.Spec.SecuritySpec

/-!
# PurpleControlCert.Core

Shared Pure-`Init` exact-rational (`ConstellationCore.RatQ`) strict-order algebra,
`ratListProd` multi-step induction lemmas, and `Fin 24` finite-quantifier helpers
strictly extending `ConstellationCore v2.0.0` with `0` duplicate theorems and
axioms `<= {propext}`.
-/

namespace PurpleControlCert.Core

open ConstellationCore
open ConstellationCore.RatQ
open PurpleControlCert.Spec

/-! ## Constructive `Int` Strict-Order Helpers -/

theorem pcc_int_mul_lt_mul_of_pos_right {a b c : Int} (h : a < b) (hc : (0 : Int) < c) :
    a * c < b * c :=
  Int.mul_lt_mul_of_pos_right h hc

theorem pcc_int_mul_lt_mul_of_pos_left {a b c : Int} (h : a < b) (hc : (0 : Int) < c) :
    c * a < c * b :=
  Int.mul_lt_mul_of_pos_left h hc

theorem pcc_int_add_lt_add_of_lt_of_le {a b c d : Int} (hab : a < b) (hcd : c ≤ d) :
    a + c < b + d :=
  Int.lt_of_lt_of_le (Int.add_lt_add_right hab c) (Int.add_le_add_left hcd b)

theorem pcc_int_add_lt_add_of_le_of_lt {a b c d : Int} (hab : a ≤ b) (hcd : c < d) :
    a + c < b + d :=
  Int.lt_of_le_of_lt (Int.add_le_add_right hab c) (Int.add_lt_add_left hcd b)

theorem pcc_int_sub_pos_of_lt {a b : Int} (h : a < b) : (0 : Int) < b - a := by
  have h1 : a + (-a) < b + (-a) := Int.add_lt_add_right h (-a)
  rw [Int.add_right_neg] at h1
  exact h1

theorem pcc_int_lt_of_sub_pos {a b : Int} (h : (0 : Int) < b - a) : a < b := by
  have h1 : (0 : Int) + a < (b - a) + a := Int.add_lt_add_right h a
  rw [Int.zero_add, Int.sub_add_cancel] at h1
  exact h1

theorem pcc_int_sub_nonneg_of_le {a b : Int} (h : a ≤ b) : (0 : Int) ≤ b - a := by
  have h1 : a + (-a) ≤ b + (-a) := Int.add_le_add_right h (-a)
  rw [Int.add_right_neg] at h1
  exact h1

theorem pcc_int_le_of_sub_nonneg {a b : Int} (h : (0 : Int) ≤ b - a) : a ≤ b := by
  have h1 : (0 : Int) + a ≤ (b - a) + a := Int.add_le_add_right h a
  rw [Int.zero_add, Int.sub_add_cancel] at h1
  exact h1

/-! ## Strict `RatQ` Order & Arithmetic Extensions -/

theorem pcc_rat_lt_trans {a b c : RatQ} (hab : RatQ.lt a b) (hbc : RatQ.lt b c) :
    RatQ.lt a c :=
  RatQ.lt_of_lt_of_le hab (RatQ.le_of_lt hbc)

theorem pcc_rat_lt_of_eqv_left {a b c : RatQ} (hab : RatQ.eqv a b) (hac : RatQ.lt a c) :
    RatQ.lt b c :=
  RatQ.lt_of_le_of_lt (RatQ.le_of_eqv (RatQ.eqv_symm hab)) hac

theorem pcc_rat_lt_of_eqv_right {a b c : RatQ} (hbc : RatQ.eqv b c) (hab : RatQ.lt a b) :
    RatQ.lt a c :=
  RatQ.lt_of_lt_of_le hab (RatQ.le_of_eqv hbc)

theorem pcc_rat_zero_lt_iff (a : RatQ) : RatQ.lt RatQ.zero a ↔ (0 : Int) < a.num := by
  unfold RatQ.lt RatQ.zero RatQ.ofInt
  simp only [Int.zero_mul, Int.natCast_one, Int.mul_one]

theorem pcc_rat_add_lt_add_right {a b : RatQ} (hab : RatQ.lt a b) (c : RatQ) :
    RatQ.lt (RatQ.add a c) (RatQ.add b c) := by
  unfold RatQ.lt at hab
  unfold RatQ.lt RatQ.add
  simp only [Int.natCast_mul]
  have hc : (0 : Int) < (c.den : Int) := RatQ.den_int_pos c
  have hcc : (0 : Int) < (c.den : Int) * (c.den : Int) := RatQ.int_mul_pos hc hc
  have h1 : a.num * (b.den : Int) * ((c.den : Int) * (c.den : Int)) <
      b.num * (a.den : Int) * ((c.den : Int) * (c.den : Int)) :=
    Int.mul_lt_mul_of_pos_right hab hcc
  have h2 := Int.add_lt_add_right h1 (c.num * (a.den : Int) * ((b.den : Int) * (c.den : Int)))
  have lhs_eq :
      (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den : Int) * (c.den : Int)) =
      a.num * (b.den : Int) * ((c.den : Int) * (c.den : Int)) +
        c.num * (a.den : Int) * ((b.den : Int) * (c.den : Int)) := by
    rw [Int.add_mul, RatQ.int_mul4 a.num (c.den : Int) (b.den : Int) (c.den : Int)]
  have rhs_eq :
      (b.num * (c.den : Int) + c.num * (b.den : Int)) * ((a.den : Int) * (c.den : Int)) =
      b.num * (a.den : Int) * ((c.den : Int) * (c.den : Int)) +
        c.num * (a.den : Int) * ((b.den : Int) * (c.den : Int)) := by
    rw [Int.add_mul, RatQ.int_mul4 b.num (c.den : Int) (a.den : Int) (c.den : Int),
      RatQ.int_mul4 c.num (b.den : Int) (a.den : Int) (c.den : Int)]
  rw [lhs_eq, rhs_eq]
  exact h2

theorem pcc_rat_add_lt_add_left {a b : RatQ} (hab : RatQ.lt a b) (c : RatQ) :
    RatQ.lt (RatQ.add c a) (RatQ.add c b) := by
  have h := pcc_rat_add_lt_add_right hab c
  exact pcc_rat_lt_of_eqv_left (RatQ.add_comm_eqv a c)
    (pcc_rat_lt_of_eqv_right (RatQ.add_comm_eqv b c) h)

theorem pcc_rat_add_lt_add_of_lt_of_le {a b c d : RatQ} (hab : RatQ.lt a b) (hcd : RatQ.le c d) :
    RatQ.lt (RatQ.add a c) (RatQ.add b d) :=
  RatQ.lt_of_lt_of_le (pcc_rat_add_lt_add_right hab c)
    (RatQ.add_le_add (RatQ.le_refl b) hcd)

theorem pcc_rat_add_lt_add_of_le_of_lt {a b c d : RatQ} (hab : RatQ.le a b) (hcd : RatQ.lt c d) :
    RatQ.lt (RatQ.add a c) (RatQ.add b d) :=
  RatQ.lt_of_le_of_lt (RatQ.add_le_add hab (RatQ.le_refl c))
    (pcc_rat_add_lt_add_left hcd b)

theorem pcc_rat_mul_lt_mul_of_pos_right {a b c : RatQ} (hab : RatQ.lt a b)
    (hc : RatQ.lt RatQ.zero c) : RatQ.lt (RatQ.mul a c) (RatQ.mul b c) := by
  unfold RatQ.lt at hab
  unfold RatQ.lt RatQ.mul
  simp only [Int.natCast_mul]
  have hcnum : (0 : Int) < c.num := RatQ.pos_num_of_zero_lt hc
  have hcden : (0 : Int) < (c.den : Int) := RatQ.den_int_pos c
  have hpos : (0 : Int) < c.num * (c.den : Int) := RatQ.int_mul_pos hcnum hcden
  have h1 := Int.mul_lt_mul_of_pos_right hab hpos
  have lhs_eq :
      a.num * c.num * ((b.den : Int) * (c.den : Int)) =
      a.num * (b.den : Int) * (c.num * (c.den : Int)) :=
    RatQ.int_mul4 a.num c.num (b.den : Int) (c.den : Int)
  have rhs_eq :
      b.num * c.num * ((a.den : Int) * (c.den : Int)) =
      b.num * (a.den : Int) * (c.num * (c.den : Int)) :=
    RatQ.int_mul4 b.num c.num (a.den : Int) (c.den : Int)
  rw [lhs_eq, rhs_eq]
  exact h1

theorem pcc_rat_mul_lt_mul_of_pos_left {a b c : RatQ} (hab : RatQ.lt a b)
    (hc : RatQ.lt RatQ.zero c) : RatQ.lt (RatQ.mul c a) (RatQ.mul c b) := by
  have h := pcc_rat_mul_lt_mul_of_pos_right hab hc
  exact pcc_rat_lt_of_eqv_left (RatQ.mul_comm_eqv a c)
    (pcc_rat_lt_of_eqv_right (RatQ.mul_comm_eqv b c) h)

theorem pcc_rat_sub_pos_of_lt {a b : RatQ} (h : RatQ.lt a b) :
    RatQ.lt RatQ.zero (RatQ.sub b a) := by
  unfold RatQ.lt at h
  unfold RatQ.lt RatQ.sub RatQ.add RatQ.neg RatQ.zero RatQ.ofInt
  simp only [Int.zero_mul, Int.natCast_one, Int.mul_one, Int.neg_mul]
  exact pcc_int_sub_pos_of_lt h

theorem pcc_rat_lt_of_sub_pos {a b : RatQ} (h : RatQ.lt RatQ.zero (RatQ.sub b a)) :
    RatQ.lt a b := by
  unfold RatQ.lt RatQ.sub RatQ.add RatQ.neg RatQ.zero RatQ.ofInt at h
  simp only [Int.zero_mul, Int.natCast_one, Int.mul_one, Int.neg_mul] at h
  unfold RatQ.lt
  exact pcc_int_lt_of_sub_pos h

theorem pcc_rat_sub_nonneg_of_le {a b : RatQ} (h : RatQ.le a b) :
    RatQ.le RatQ.zero (RatQ.sub b a) := by
  unfold RatQ.le at h
  unfold RatQ.le RatQ.sub RatQ.add RatQ.neg RatQ.zero RatQ.ofInt
  simp only [Int.zero_mul, Int.natCast_one, Int.mul_one, Int.neg_mul]
  exact pcc_int_sub_nonneg_of_le h

theorem pcc_rat_le_of_sub_nonneg {a b : RatQ} (h : RatQ.le RatQ.zero (RatQ.sub b a)) :
    RatQ.le a b := by
  unfold RatQ.le RatQ.sub RatQ.add RatQ.neg RatQ.zero RatQ.ofInt at h
  simp only [Int.zero_mul, Int.natCast_one, Int.mul_one, Int.neg_mul] at h
  unfold RatQ.le
  exact pcc_int_le_of_sub_nonneg h

theorem pcc_rat_sub_lt_zero_of_lt {a b : RatQ} (h : RatQ.lt a b) :
    RatQ.lt (RatQ.sub a b) RatQ.zero := by
  unfold RatQ.lt at h
  unfold RatQ.lt RatQ.sub RatQ.add RatQ.neg RatQ.zero RatQ.ofInt
  simp only [Int.zero_mul, Int.natCast_one, Int.mul_one, Int.neg_mul]
  have h1 : a.num * (b.den : Int) + -(b.num * (a.den : Int)) <
      b.num * (a.den : Int) + -(b.num * (a.den : Int)) :=
    Int.add_lt_add_right h (-(b.num * (a.den : Int)))
  rw [Int.add_right_neg] at h1
  exact h1

theorem pcc_rat_lt_divPos_iff (a b c : RatQ) (hb : RatQ.lt RatQ.zero b) :
    RatQ.lt c (RatQ.divPos a b hb) ↔ RatQ.lt (RatQ.mul c b) a := by
  have hbnum : (0 : Int) < b.num := RatQ.pos_num_of_zero_lt hb
  have htoNat : ((b.num.toNat : Nat) : Int) = b.num :=
    Int.toNat_of_nonneg (Int.le_of_lt hbnum)
  unfold RatQ.lt RatQ.divPos RatQ.mul
  simp only [Int.natCast_mul, htoNat]
  have h1 : c.num * ((a.den : Int) * b.num) = c.num * b.num * (a.den : Int) := by
    rw [Int.mul_comm (a.den : Int) b.num, ← Int.mul_assoc]
  have h2 : a.num * (b.den : Int) * (c.den : Int) = a.num * ((c.den : Int) * (b.den : Int)) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (c.den : Int)]
  rw [h1, h2]

theorem pcc_rat_divPos_lt_iff (a b c : RatQ) (hb : RatQ.lt RatQ.zero b) :
    RatQ.lt (RatQ.divPos a b hb) c ↔ RatQ.lt a (RatQ.mul c b) := by
  have hbnum : (0 : Int) < b.num := RatQ.pos_num_of_zero_lt hb
  have htoNat : ((b.num.toNat : Nat) : Int) = b.num :=
    Int.toNat_of_nonneg (Int.le_of_lt hbnum)
  unfold RatQ.lt RatQ.divPos RatQ.mul
  simp only [Int.natCast_mul, htoNat]
  have h1 : a.num * (b.den : Int) * (c.den : Int) = a.num * ((c.den : Int) * (b.den : Int)) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (c.den : Int)]
  have h2 : c.num * ((a.den : Int) * b.num) = c.num * b.num * (a.den : Int) := by
    rw [Int.mul_comm (a.den : Int) b.num, ← Int.mul_assoc]
  rw [h1, h2]

theorem pcc_rat_divPos_lt_divPos_of_den_gt {num d1 d2 : RatQ}
    (hnum : RatQ.lt RatQ.zero num)
    (hd1 : RatQ.lt RatQ.zero d1)
    (hd2 : RatQ.lt RatQ.zero d2)
    (hgt : RatQ.lt d1 d2) :
    RatQ.lt (RatQ.divPos num d2 hd2) (RatQ.divPos num d1 hd1) := by
  have hnum_pos : (0 : Int) < num.num := RatQ.pos_num_of_zero_lt hnum
  have hd1_pos : (0 : Int) < d1.num := RatQ.pos_num_of_zero_lt hd1
  have hd2_pos : (0 : Int) < d2.num := RatQ.pos_num_of_zero_lt hd2
  have ht1 : ((d1.num.toNat : Nat) : Int) = d1.num := Int.toNat_of_nonneg (Int.le_of_lt hd1_pos)
  have ht2 : ((d2.num.toNat : Nat) : Int) = d2.num := Int.toNat_of_nonneg (Int.le_of_lt hd2_pos)
  have hnden : (0 : Int) < (num.den : Int) := RatQ.den_int_pos num
  have hscale : (0 : Int) < num.num * (num.den : Int) := RatQ.int_mul_pos hnum_pos hnden
  unfold RatQ.lt at hgt
  unfold RatQ.lt RatQ.divPos
  simp only [Int.natCast_mul, ht1, ht2]
  have hscaled := Int.mul_lt_mul_of_pos_left hgt hscale
  have lhs_eq :
      num.num * (d2.den : Int) * ((num.den : Int) * d1.num) =
      num.num * (num.den : Int) * (d1.num * (d2.den : Int)) := by
    rw [RatQ.int_mul4, Int.mul_comm (d2.den : Int) d1.num]
  have rhs_eq :
      num.num * (d1.den : Int) * ((num.den : Int) * d2.num) =
      num.num * (num.den : Int) * (d2.num * (d1.den : Int)) := by
    rw [RatQ.int_mul4, Int.mul_comm (d1.den : Int) d2.num]
  rw [lhs_eq, rhs_eq]
  exact hscaled

theorem pcc_rat_divPos_one_eqv (a : RatQ) (h1 : RatQ.lt RatQ.zero RatQ.one) :
    RatQ.eqv (RatQ.divPos a RatQ.one h1) a := by
  unfold RatQ.eqv RatQ.divPos RatQ.one RatQ.ofInt
  simp only [Int.natCast_one, Int.mul_one]
  change a.num * (a.den : Int) = a.num * ((a.den * 1 : Nat) : Int)
  rw [Nat.mul_one]

theorem pcc_rat_divPos_self_eqv (a : RatQ) (ha : RatQ.lt RatQ.zero a) :
    RatQ.eqv (RatQ.divPos a a ha) RatQ.one := by
  have hanum : (0 : Int) < a.num := RatQ.pos_num_of_zero_lt ha
  have hto : ((a.num.toNat : Nat) : Int) = a.num := Int.toNat_of_nonneg (Int.le_of_lt hanum)
  unfold RatQ.eqv RatQ.divPos RatQ.one RatQ.ofInt
  simp only [Int.natCast_mul, Int.natCast_one, hto, Int.mul_one, Int.one_mul]
  exact Int.mul_comm a.num (a.den : Int)

theorem pcc_rat_add_sub_cancel_eqv (a b : RatQ) :
    RatQ.eqv (RatQ.add (RatQ.sub a b) b) a := by
  unfold RatQ.eqv RatQ.sub RatQ.add RatQ.neg
  simp only [Int.natCast_mul, Int.neg_mul]
  rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.neg_mul, Int.neg_mul]
  have hc :
      -(b.num * (a.den : Int) * (b.den : Int) * (a.den : Int)) +
        b.num * ((a.den : Int) * (b.den : Int)) * (a.den : Int) = 0 := by
    rw [← Int.mul_assoc b.num (a.den : Int) (b.den : Int)]
    exact Int.add_left_neg _
  rw [Int.add_assoc, hc, Int.add_zero]
  rw [Int.mul_assoc a.num (b.den : Int) (b.den : Int)]
  rw [Int.mul_assoc a.num ((b.den : Int) * (b.den : Int)) (a.den : Int)]
  have hd : (b.den : Int) * (b.den : Int) * (a.den : Int) =
      (a.den : Int) * (b.den : Int) * (b.den : Int) := by
    rw [Int.mul_comm ((b.den : Int) * (b.den : Int)) (a.den : Int), ← Int.mul_assoc]
  rw [hd]

theorem pcc_rat_sub_lt_sub_of_lt_right {a b c : RatQ} (h : RatQ.lt b c) :
    RatQ.lt (RatQ.sub a c) (RatQ.sub a b) := by
  unfold RatQ.lt at h
  unfold RatQ.lt RatQ.sub RatQ.add RatQ.neg
  simp only [Int.natCast_mul, Int.neg_mul]
  have ha : (0 : Int) < (a.den : Int) := RatQ.den_int_pos a
  have haa : (0 : Int) < (a.den : Int) * (a.den : Int) := RatQ.int_mul_pos ha ha
  have h1 : b.num * (c.den : Int) * ((a.den : Int) * (a.den : Int)) <
      c.num * (b.den : Int) * ((a.den : Int) * (a.den : Int)) :=
    Int.mul_lt_mul_of_pos_right h haa
  have hneg : -(c.num * (b.den : Int) * ((a.den : Int) * (a.den : Int))) <
      -(b.num * (c.den : Int) * ((a.den : Int) * (a.den : Int))) :=
    Int.neg_lt_neg h1
  have h2 := Int.add_lt_add_left hneg (a.num * (a.den : Int) * ((b.den : Int) * (c.den : Int)))
  have lhs_eq :
      (a.num * (c.den : Int) + -(c.num * (a.den : Int))) * ((a.den : Int) * (b.den : Int)) =
      a.num * (a.den : Int) * ((b.den : Int) * (c.den : Int)) +
        -(c.num * (b.den : Int) * ((a.den : Int) * (a.den : Int))) := by
    rw [Int.add_mul, Int.neg_mul]
    have t1 : a.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) =
        a.num * (a.den : Int) * ((b.den : Int) * (c.den : Int)) := by
      rw [RatQ.int_mul4, Int.mul_comm (c.den : Int) (b.den : Int)]
    have t2 : c.num * (a.den : Int) * ((a.den : Int) * (b.den : Int)) =
        c.num * (b.den : Int) * ((a.den : Int) * (a.den : Int)) := by
      rw [Int.mul_comm (a.den : Int) (b.den : Int), RatQ.int_mul4]
    rw [t1, t2]
  have rhs_eq :
      (a.num * (b.den : Int) + -(b.num * (a.den : Int))) * ((a.den : Int) * (c.den : Int)) =
      a.num * (a.den : Int) * ((b.den : Int) * (c.den : Int)) +
        -(b.num * (c.den : Int) * ((a.den : Int) * (a.den : Int))) := by
    rw [Int.add_mul, Int.neg_mul]
    have t1 : a.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) =
        a.num * (a.den : Int) * ((b.den : Int) * (c.den : Int)) :=
      RatQ.int_mul4 a.num (b.den : Int) (a.den : Int) (c.den : Int)
    have t2 : b.num * (a.den : Int) * ((a.den : Int) * (c.den : Int)) =
        b.num * (c.den : Int) * ((a.den : Int) * (a.den : Int)) := by
      rw [Int.mul_comm (a.den : Int) (c.den : Int), RatQ.int_mul4]
    rw [t1, t2]
  rw [lhs_eq, rhs_eq]
  exact h2

theorem pcc_rat_add_pos_pos {a b : RatQ} (ha : RatQ.lt RatQ.zero a) (hb : RatQ.lt RatQ.zero b) :
    RatQ.lt RatQ.zero (RatQ.add a b) := by
  have h := pcc_rat_add_lt_add_of_lt_of_le ha (RatQ.le_of_lt hb)
  exact pcc_rat_lt_of_eqv_left (RatQ.add_zero_eqv RatQ.zero) h

theorem pcc_rat_add_pos_nonneg {a b : RatQ} (ha : RatQ.lt RatQ.zero a) (hb : RatQ.le RatQ.zero b) :
    RatQ.lt RatQ.zero (RatQ.add a b) := by
  have h := pcc_rat_add_lt_add_of_lt_of_le ha hb
  exact pcc_rat_lt_of_eqv_left (RatQ.add_zero_eqv RatQ.zero) h

theorem pcc_rat_add_nonneg_nonneg {a b : RatQ} (ha : RatQ.le RatQ.zero a) (hb : RatQ.le RatQ.zero b) :
    RatQ.le RatQ.zero (RatQ.add a b) := by
  have h := RatQ.add_le_add ha hb
  exact RatQ.le_of_eqv_left (RatQ.add_zero_eqv RatQ.zero) h

/-! ## Multi-Step `ratListProd` Induction Lemmas -/

theorem pcc_ratListProd_nil : ratListProd [] = RatQ.one := rfl

theorem pcc_ratListProd_cons (x : RatQ) (xs : List RatQ) :
    ratListProd (x :: xs) = RatQ.mul x (ratListProd xs) := rfl

theorem pcc_ratListProd_pos :
    ∀ (xs : List RatQ), (∀ x, x ∈ xs → RatQ.lt RatQ.zero x) →
      RatQ.lt RatQ.zero (ratListProd xs)
  | [], _ => by decide
  | x :: xs, hall => by
    have hx : RatQ.lt RatQ.zero x := hall x (List.Mem.head xs)
    have hxs : RatQ.lt RatQ.zero (ratListProd xs) :=
      pcc_ratListProd_pos xs (fun y hy => hall y (List.Mem.tail x hy))
    exact RatQ.mul_pos hx hxs

theorem pcc_ratListProd_nonneg :
    ∀ (xs : List RatQ), (∀ x, x ∈ xs → RatQ.le RatQ.zero x) →
      RatQ.le RatQ.zero (ratListProd xs)
  | [], _ => by decide
  | x :: xs, hall => by
    have hx : RatQ.le RatQ.zero x := hall x (List.Mem.head xs)
    have hxs : RatQ.le RatQ.zero (ratListProd xs) :=
      pcc_ratListProd_nonneg xs (fun y hy => hall y (List.Mem.tail x hy))
    exact RatQ.mul_nonneg hx hxs

theorem pcc_ratListProd_le_one :
    ∀ (xs : List RatQ), (∀ x, x ∈ xs → RatQ.le RatQ.zero x ∧ RatQ.le x RatQ.one) →
      RatQ.le (ratListProd xs) RatQ.one
  | [], _ => RatQ.le_refl RatQ.one
  | x :: xs, hall => by
    have hx := hall x (List.Mem.head xs)
    have hxs_le : RatQ.le (ratListProd xs) RatQ.one :=
      pcc_ratListProd_le_one xs (fun y hy => hall y (List.Mem.tail x hy))
    have h1 : RatQ.le (RatQ.mul x (ratListProd xs)) (RatQ.mul x RatQ.one) :=
      RatQ.mul_le_mul_of_nonneg_left hxs_le hx.1
    have h2 : RatQ.le (RatQ.mul x RatQ.one) x := RatQ.le_of_eqv (RatQ.mul_one_eqv x)
    exact RatQ.le_trans (RatQ.le_trans h1 h2) hx.2

theorem pcc_ratListProd_lt_one_of_exists :
    ∀ (xs : List RatQ),
      (∀ x, x ∈ xs → RatQ.le RatQ.zero x ∧ RatQ.le x RatQ.one) →
      (∃ x, x ∈ xs ∧ RatQ.lt x RatQ.one) →
      RatQ.lt (ratListProd xs) RatQ.one
  | [], _, ⟨_, hmem, _⟩ => nomatch hmem
  | x :: xs, hall, ⟨w, hmem, hwlt⟩ => by
    have hx := hall x (List.Mem.head xs)
    have htail : ∀ y, y ∈ xs → RatQ.le RatQ.zero y ∧ RatQ.le y RatQ.one :=
      fun y hy => hall y (List.Mem.tail x hy)
    have hprod_le : RatQ.le (ratListProd xs) RatQ.one := pcc_ratListProd_le_one xs htail
    cases hmem with
    | head _ =>
      have h1 : RatQ.le (RatQ.mul x (ratListProd xs)) (RatQ.mul x RatQ.one) :=
        RatQ.mul_le_mul_of_nonneg_left hprod_le hx.1
      have h2 : RatQ.le (RatQ.mul x RatQ.one) x := RatQ.le_of_eqv (RatQ.mul_one_eqv x)
      exact RatQ.lt_of_le_of_lt (RatQ.le_trans h1 h2) hwlt
    | tail _ hmem_xs =>
      have hsub : RatQ.lt (ratListProd xs) RatQ.one :=
        pcc_ratListProd_lt_one_of_exists xs htail ⟨w, hmem_xs, hwlt⟩
      have hxnn : (0 : Int) ≤ x.num := (RatQ.zero_le_iff x).mp hx.1
      match hxnum : x.num with
      | Int.ofNat 0 =>
        have hz : x.num = 0 := hxnum
        unfold ratListProd RatQ.lt RatQ.mul RatQ.one RatQ.ofInt
        rw [hz]
        simp only [Int.zero_mul, Int.one_mul]
        exact RatQ.den_int_pos (RatQ.mul x (ratListProd xs))
      | Int.ofNat (k + 1) =>
        have hxpos : RatQ.lt RatQ.zero x := by
          unfold RatQ.lt RatQ.zero RatQ.ofInt
          rw [hxnum]
          simp only [Int.zero_mul, Int.natCast_one, Int.mul_one]
          exact Int.ofNat_lt.mpr (Nat.zero_lt_succ k)
        have h1 : RatQ.lt (RatQ.mul x (ratListProd xs)) (RatQ.mul x RatQ.one) :=
          pcc_rat_mul_lt_mul_of_pos_left hsub hxpos
        have h2 : RatQ.le (RatQ.mul x RatQ.one) x := RatQ.le_of_eqv (RatQ.mul_one_eqv x)
        exact RatQ.lt_of_lt_of_le h1 (RatQ.le_trans h2 hx.2)
      | Int.negSucc k =>
        rw [hxnum] at hxnn
        exact False.elim (Int.lt_irrefl 0 (Int.lt_of_le_of_lt hxnn (Int.negSucc_lt_zero k)))

theorem pcc_ratListProd_append (xs ys : List RatQ) :
    RatQ.eqv (ratListProd (xs ++ ys)) (RatQ.mul (ratListProd xs) (ratListProd ys)) := by
  induction xs with
  | nil =>
    exact RatQ.eqv_symm (RatQ.one_mul_eqv (ratListProd ys))
  | cons x xs ih =>
    have h1 : RatQ.eqv (RatQ.mul x (ratListProd (xs ++ ys)))
        (RatQ.mul x (RatQ.mul (ratListProd xs) (ratListProd ys))) :=
      RatQ.mul_eqv_mul (RatQ.eqv_refl x) ih
    have h2 : RatQ.eqv (RatQ.mul x (RatQ.mul (ratListProd xs) (ratListProd ys)))
        (RatQ.mul (RatQ.mul x (ratListProd xs)) (ratListProd ys)) :=
      RatQ.eqv_symm (RatQ.mul_assoc_eqv x (ratListProd xs) (ratListProd ys))
    exact RatQ.eqv_trans h1 h2

/-- Constructive boolean existential check over `List` (zero `Classical.choice` / `Quot.sound`). -/
def pccCheckAny {α : Type} (p : α → Bool) : List α → Bool
  | [] => false
  | x :: xs => p x || pccCheckAny p xs

theorem pccCheckAny_sound {α : Type} (p : α → Bool) :
    ∀ (xs : List α), pccCheckAny p xs = true → ∃ x, x ∈ xs ∧ p x = true
  | [], h => Bool.noConfusion h
  | x :: xs, h => by
    unfold pccCheckAny at h
    cases hx : p x with
    | true => exact ⟨x, List.Mem.head xs, hx⟩
    | false =>
      rw [hx] at h
      have ⟨y, hy, hpy⟩ := pccCheckAny_sound p xs h
      exact ⟨y, List.Mem.tail x hy, hpy⟩

/-! ## Constructive `Fin n` Boolean Quantifiers (Zero `Classical.choice` / `Quot.sound`) -/

def pccAnyFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, f => f ⟨n, Nat.lt_succ_self n⟩ || pccAnyFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

def pccAllFin : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f ⟨n, Nat.lt_succ_self n⟩ && pccAllFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

theorem pccAnyFin_eq_true_iff :
    ∀ (n : Nat) (f : Fin n → Bool), pccAnyFin n f = true ↔ ∃ i : Fin n, f i = true
  | 0, _ =>
    ⟨fun h => Bool.noConfusion h, fun ⟨i, _⟩ => (Nat.not_lt_zero i.val i.isLt).elim⟩
  | n + 1, f => by
    unfold pccAnyFin
    constructor
    · intro h
      cases hlast : f ⟨n, Nat.lt_succ_self n⟩ with
      | true => exact ⟨⟨n, Nat.lt_succ_self n⟩, hlast⟩
      | false =>
        rw [hlast] at h
        have hrest : pccAnyFin n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = true := h
        have ⟨i, hi⟩ := (pccAnyFin_eq_true_iff n _).mp hrest
        exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩
    · intro ⟨i, hi⟩
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with
      | inl hlt =>
        have hsub : pccAnyFin n (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) = true :=
          (pccAnyFin_eq_true_iff n _).mpr ⟨⟨i.val, hlt⟩, hi⟩
        rw [hsub, Bool.or_true]
      | inr heq =>
        have hfin : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.eq_of_val_eq heq
        rw [hfin] at hi
        rw [hi, Bool.true_or]

theorem pccAllFin_eq_true_iff :
    ∀ (n : Nat) (f : Fin n → Bool), pccAllFin n f = true ↔ ∀ i : Fin n, f i = true
  | 0, _ =>
    ⟨fun _ i => (Nat.not_lt_zero i.val i.isLt).elim, fun _ => rfl⟩
  | n + 1, f => by
    unfold pccAllFin
    constructor
    · intro h i
      have hlast : f ⟨n, Nat.lt_succ_self n⟩ = true := ConstellationCore.CertComb.bool_and_left h
      have hrest : pccAllFin n (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) = true :=
        ConstellationCore.CertComb.bool_and_right h
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with
      | inl hlt =>
        exact (pccAllFin_eq_true_iff n _).mp hrest ⟨i.val, hlt⟩
      | inr heq =>
        have hfin : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.eq_of_val_eq heq
        rw [hfin]
        exact hlast
    · intro hall
      have hlast : f ⟨n, Nat.lt_succ_self n⟩ = true := hall ⟨n, Nat.lt_succ_self n⟩
      have hrest : pccAllFin n (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) = true :=
        (pccAllFin_eq_true_iff n _).mpr (fun j => hall ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
      rw [hlast, hrest]
      rfl

/-- Strict `finSum` inequality when `f i <= g i` everywhere and `f i0 < g i0` at some `i0`. -/
theorem pcc_finSum_lt_of_pointwise_strict :
    ∀ {n : Nat} {f g : Fin n → Int},
      (∀ i, f i ≤ g i) →
      (∃ i0, f i0 < g i0) →
      ConstellationCore.FinSum.finSum n f < ConstellationCore.FinSum.finSum n g
  | 0, _, _, _, ⟨i0, _⟩ => (Nat.not_lt_zero i0.val i0.isLt).elim
  | n + 1, f, g, hle, ⟨i0, hlt⟩ => by
    rw [ConstellationCore.FinSum.finSum_succ, ConstellationCore.FinSum.finSum_succ]
    have hle_init : ∀ i : Fin n, f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≤ g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ :=
      fun i => hle ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i0.isLt) with
    | inl hlt_idx =>
      have hsum_lt := pcc_finSum_lt_of_pointwise_strict hle_init ⟨⟨i0.val, hlt_idx⟩, hlt⟩
      exact pcc_int_add_lt_add_of_lt_of_le hsum_lt (hle ⟨n, Nat.lt_succ_self n⟩)
    | inr heq_idx =>
      have hsum_le : ConstellationCore.FinSum.finSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ≤
          ConstellationCore.FinSum.finSum n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) :=
        ConstellationCore.FinSum.finSum_le_of_pointwise hle_init
      have hfin : i0 = ⟨n, Nat.lt_succ_self n⟩ := Fin.eq_of_val_eq heq_idx
      rw [hfin] at hlt
      exact pcc_int_add_lt_add_of_le_of_lt hsum_le hlt

end PurpleControlCert.Core
