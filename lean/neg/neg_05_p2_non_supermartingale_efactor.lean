import PurpleControlCert

/-! Negative control 05 (P2 Ville): non-supermartingale factors `> 1` must fail `evalSupermartingaleFactors`. -/

open ConstellationCore.RatQ
open PurpleControlCert.Spec

example :
    evalSupermartingaleFactors
      { initWealth := one, factors := [mkQ 3 2, ofNat 2], alpha := mkQ 1 20 } = true := by
  decide
