import PurpleControlCert

/-! Negative control 04 (P2 Calibration): one-sided `TNR = 0` collapse must fail `evalTwoSidedTnrLift`. -/

open ConstellationCore.RatQ
open PurpleControlCert.Spec

example :
    evalTwoSidedTnrLift
      { pi := mkQ 1 5, tpr := one, tnrBad := zero, tnrGood := zero } = true := by
  decide
