import PurpleControlCert

/-! Negative control 11 (P5 OWASP): inert 4-layer tool gateway (`p_tool = 1` across all layers) must fail `evalOwaspGatewayStack`. -/

open ConstellationCore.RatQ
open PurpleControlCert.Spec

example :
    evalOwaspGatewayStack
      { pLlm := mkQ 3 5, layers := [one, one, one, one] } = true := by
  decide
