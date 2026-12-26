import Vendor.ConstellationCoreSingle
import PurpleControlCert.Core

/-!
# PurpleControlCert.Spec.GaloisCoverage (Tier-2 Model — Pillar P3)

Exact 24-threat `CTCM-v2` Galois lattice (`Fin 24 → Bool`, 24-bit `Nat` masks,
`ConstellationCore.FinSum.finSum 24` weighted residual surface) and rational `P11`.
-/

namespace PurpleControlCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.FinSum
open PurpleControlCert.Core

/-- 24-threat `CTCM-v2` mask (`S1..S6`, 4 threats per surface). -/
abbrev ThreatMask24 := Fin 24 → Bool

/-- 24-control `CTCM-v2` mask. -/
abbrev ControlMask24 := Fin 24 → Bool

/-- Pointwise partial order on 24-bit boolean masks. -/
def maskLe24 (a b : Fin 24 → Bool) : Prop :=
  ∀ i : Fin 24, a i = true → b i = true

/-- Decidable pointwise inclusion check on 24-bit masks. -/
def maskLe24Bool (a b : Fin 24 → Bool) : Bool :=
  pccAllFin 24 (fun i => !a i || b i)

/-- Lower adjoint `alpha`: threats covered by at least one active control under `rel`. -/
def galoisAlpha24 (rel : Fin 24 → Fin 24 → Bool) (C : ControlMask24) : ThreatMask24 :=
  fun t => pccAnyFin 24 (fun c => C c && rel c t)

/-- Upper adjoint `gamma`: controls whose entire threat footprint lies inside `T`. -/
def galoisGamma24 (rel : Fin 24 → Fin 24 → Bool) (T : ThreatMask24) : ControlMask24 :=
  fun c => pccAllFin 24 (fun t => !rel c t || T t)

/-- Canonical `CTCM-v2` 24×24 relation: control `c` covers threat `c` plus cross-surface immunization links. -/
def ctcmV2Rel (c t : Fin 24) : Bool :=
  decide (c.val = t.val) || (decide (c.val = 0) && decide (t.val = 4)) ||
    (decide (c.val = 8) && decide (t.val = 9))

/-- Decode a 24-bit `Nat` bitmask into `Fin 24 → Bool`. -/
def natMaskToFin24 (mask : Nat) : Fin 24 → Bool :=
  fun i => decide ((mask / (2 ^ i.val)) % 2 = 1)

/-- Weighted covered threat surface via `ConstellationCore.FinSum.finSum 24`. -/
def coveredSurface24 (weights : Fin 24 → Int) (cov : ThreatMask24) : Int :=
  finSum 24 (fun t => if cov t then weights t else 0)

/-- Weighted residual uncovered threat surface via `ConstellationCore.FinSum.finSum 24`. -/
def residualSurface24 (weights : Fin 24 → Int) (cov : ThreatMask24) : Int :=
  finSum 24 (fun t => if cov t then 0 else weights t)

/-- Total universe threat weight via `ConstellationCore.FinSum.finSum 24`. -/
def totalSurface24 (weights : Fin 24 → Int) : Int :=
  finSum 24 weights

/-- Clean P3 Galois coverage gate: verifies `T` is covered by `alpha(C)` with zero uncovered required threats. -/
def evalGaloisClosureAdmit (rel : Fin 24 → Fin 24 → Bool)
    (controls : ControlMask24) (requiredThreats : ThreatMask24) : Bool :=
  maskLe24Bool requiredThreats (galoisAlpha24 rel controls)

structure RationalSurfaceConfig where
  uTotal : RatQ
  cOld : RatQ
  cAdded : RatQ

def evalRationalSurfaceContraction (cfg : RationalSurfaceConfig) : Bool :=
  RatQ.bltRat RatQ.zero cfg.cAdded &&
    RatQ.bleRat (RatQ.add cfg.cOld cfg.cAdded) cfg.uTotal

end PurpleControlCert.Spec
