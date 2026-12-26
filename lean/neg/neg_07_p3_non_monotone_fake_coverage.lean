import PurpleControlCert

/-! Negative control 07 (P3 Galois): non-monotone coverage claim shrinking controls must fail `maskLe24Bool`. -/

open PurpleControlCert.Spec

example :
    maskLe24Bool
      (galoisAlpha24 ctcmV2Rel (natMaskToFin24 0x000003))
      (galoisAlpha24 ctcmV2Rel (natMaskToFin24 0x000001)) = true := by
  decide
