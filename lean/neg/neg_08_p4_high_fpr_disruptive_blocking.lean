import PurpleControlCert

/-! Negative control 08 (P4 Immune): high-FPR disruptive blocking (`20% > 2%` cap) must fail `evalImmuneCalibration`. -/

open ConstellationCore.RatQ
open PurpleControlCert.Spec

example :
    evalImmuneCalibration
      { fprHi := mkQ 1 2, fprLo := mkQ 1 5, leakHi := mkQ 1 10, leakLo := mkQ 1 20,
        cFp := ofNat 40, cFn := ofNat 100, fprCap := mkQ 1 50 } = true := by
  decide
