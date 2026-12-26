import PurpleControlCert

/-! Negative control 06 (P3 Galois): single-control mask leaving 22 threats uncovered must fail `evalGaloisClosureAdmit`. -/

open PurpleControlCert.Spec

example :
    evalGaloisClosureAdmit ctcmV2Rel (natMaskToFin24 0x000001) (fun _ => true) = true := by
  decide
