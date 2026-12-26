import PurpleControlCert

/-! Negative control 09 (P4 Via Negativa): leaky formal replacement (`pFormal > pHeur`) must fail `evalViaNegativa`. -/

open ConstellationCore.RatQ
open PurpleControlCert.Spec

example :
    evalViaNegativa
      { m := ofNat 4, cHeur := ofNat 3, cFormal := ofNat 2,
        pHeur := mkQ 1 10, pFormal := mkQ 1 5, loss := ofNat 50 } = true := by
  decide
