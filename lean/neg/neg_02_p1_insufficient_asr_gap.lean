import PurpleControlCert

/-! Negative control 02 (P1 Stackelberg): insufficient ASR reduction gap (`5/100 <= 10/100`) must fail. -/

open ConstellationCore.RatQ
open PurpleControlCert.Spec

example :
    evalStackelbergAdmit
      { asrBefore := mkQ 5 10, asrAfter := mkQ 45 100, cBreach := ofNat 100, cImm := ofNat 10 } = true := by
  decide
