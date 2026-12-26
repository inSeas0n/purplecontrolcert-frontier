import Vendor.ConstellationCoreSingle
import PurpleControlCert.Spec.SecuritySpec
import PurpleControlCert.Core
import PurpleControlCert.Spec.StackelbergAdaptive
import PurpleControlCert.Spec.AnytimeCalibration
import PurpleControlCert.Spec.GaloisCoverage
import PurpleControlCert.Spec.ImmuneEquilibrium
import PurpleControlCert.Spec.RsiControlDecorrelation
import PurpleControlCert.Proofs.StackelbergAdaptive
import PurpleControlCert.Proofs.AnytimeCalibration
import PurpleControlCert.Proofs.GaloisCoverage
import PurpleControlCert.Proofs.ImmuneEquilibrium
import PurpleControlCert.Proofs.RsiControlDecorrelation
import PurpleControlCert.Proofs.Compositional
import PurpleControlCert.BugInjection.All

/-!
# PurpleControlCert Root Module

Re-exports the complete Pure-`Init` Lean `4.37.0` 5-pillar formal verification
tower (`P1`–`P5`, laws `P5`–`P18`, compositional crown, and all `5/5`
`BugInjection.Mutants.M01..M05` disproofs) and certifies `WireJson` LF-hygiene
via `ConstellationCore.WireJson`.
-/

namespace PurpleControlCert

open ConstellationCore.WireJson
open ConstellationCore.WireJson.Golden

/-- Zero-axiom `WireJson` JSON-escaping LF-hygiene certificate. -/
theorem purplecontrolcert_wire_json_lf_hygiene (cs : List Char) :
    noRawCrLfChars (jsonEscapeChars cs) = true :=
  jsonEscapeChars_noRawCrLf cs

/-- Zero-axiom `WireJson` golden-vector array LF-hygiene certificate. -/
theorem purplecontrolcert_golden_rows_lf_hygiene
    (rows : List (List Char × List Char × Bool × List Char))
    (hpayloads : ∀ r, r ∈ rows → noRawCrLfChars r.2.2.2 = true) :
    noRawCrLfChars (buildGoldenRowsChars rows) = true :=
  buildGoldenRowsChars_noRawCrLf rows hpayloads

end PurpleControlCert
