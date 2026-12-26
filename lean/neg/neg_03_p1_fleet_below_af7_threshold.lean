import PurpleControlCert

/-! Negative control 03 (P1 AF-7): fleet size `N_fleet = 2` below break-even `c_gate / (p_esc * l_patch) = 3` must fail. -/

open ConstellationCore.RatQ
open PurpleControlCert.Spec

example :
    evalFleetBreakeven
      { nFleet := ofNat 2, pEsc := mkQ 1 10, lPatch := ofNat 10, cGate := ofNat 3 } = true := by
  decide
