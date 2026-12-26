import PurpleControlCert

/-! Negative control 12 (P5 RSI Control): cover-only blind probe (`pProbe = pCover`) must fail `evalRsiProbeDominance`. -/

open ConstellationCore.RatQ
open PurpleControlCert.Spec

example :
    evalRsiProbeDominance
      { pInstall := mkQ 1 4, pCover := mkQ 1 10, pProbe := mkQ 1 10 } = true := by
  decide
