import PurpleControlCert

/-! Negative control 10 (P5 Law 5D1): same-family `rho = 1` collapse to `k_eff = 1` must fail `evalCrossFamilyDecorrelation`. -/

open ConstellationCore.RatQ
open PurpleControlCert.Spec

example :
    evalCrossFamilyDecorrelation
      { k := ofNat 4, rhoCross := one, rhoSame := one } = true := by
  decide
