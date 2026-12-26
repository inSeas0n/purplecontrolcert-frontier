import PurpleControlCert

/-! Negative control 01 (P1 Stackelberg): `c_breach = 0` must fail `evalStackelbergAdmit`. -/

open ConstellationCore.RatQ
open PurpleControlCert.Spec

example :
    evalStackelbergAdmit
      { asrBefore := mkQ 9 10, asrAfter := mkQ 1 10, cBreach := zero, cImm := ofNat 10 } = true := by
  decide
