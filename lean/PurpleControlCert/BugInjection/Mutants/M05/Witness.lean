import Vendor.ConstellationCoreSingle
import PurpleControlCert.Spec.RsiControlDecorrelation

/-!
# BugInjection Mutant M05 (Pillar P5 — RSI Control & Law 5D1): Witness

Mutant `M05` relaxes strict decorrelation (`rhoCross < rhoSame`) to non-strict
(`rhoCross <= rhoSame`) in `evalCrossFamilyDecorrelation`, admitting same-family
ensembles (`rhoCross = rhoSame = 1`) that collapse to `k_eff = 1`.
-/

namespace PurpleControlCert.BugInjection.M05

open ConstellationCore
open ConstellationCore.RatQ
open PurpleControlCert.Spec

/-- Safety property: cross-family denominator is strictly smaller than same-family denominator (`k_eff` lift). -/
def m05Safety (e : CrossFamilyEnsemble) : Prop :=
  RatQ.lt (kEffDen e.k e.rhoCross) (kEffDen e.k e.rhoSame)

/-- Clean Tier-2 Law-`5D1` cross-family decorrelation guard. -/
def m05CleanAdmit (e : CrossFamilyEnsemble) : Bool :=
  evalCrossFamilyDecorrelation e

/-- Mutated guard: relaxes strict `bltRat e.rhoCross e.rhoSame` to `bleRat`. -/
def m05BuggyAdmit (e : CrossFamilyEnsemble) : Bool :=
  RatQ.bleRat (RatQ.ofNat 2) e.k &&
    RatQ.bleRat RatQ.zero e.rhoCross &&
    RatQ.bleRat e.rhoCross e.rhoSame &&
    RatQ.bleRat e.rhoSame RatQ.one

/-- Concrete adversarial witness: same-family `k = 4`, `rhoCross = rhoSame = 1` (`k_eff = 1`). -/
def m05Witness : CrossFamilyEnsemble :=
  { k := RatQ.ofNat 4
    rhoCross := RatQ.one
    rhoSame := RatQ.one }

/-- Valid clean-path inhabitant proving `m05CleanAdmit` is non-vacuous. -/
def m05ValidSample : CrossFamilyEnsemble :=
  { k := RatQ.ofNat 3
    rhoCross := RatQ.mkQ 1 10
    rhoSame := RatQ.mkQ 9 10 }

end PurpleControlCert.BugInjection.M05
