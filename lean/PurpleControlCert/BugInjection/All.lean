import PurpleControlCert.BugInjection.Mutants.M01.Witness
import PurpleControlCert.BugInjection.Mutants.M01.NonVacuity
import PurpleControlCert.BugInjection.Mutants.M01.Disproof
import PurpleControlCert.BugInjection.Mutants.M02.Witness
import PurpleControlCert.BugInjection.Mutants.M02.NonVacuity
import PurpleControlCert.BugInjection.Mutants.M02.Disproof
import PurpleControlCert.BugInjection.Mutants.M03.Witness
import PurpleControlCert.BugInjection.Mutants.M03.NonVacuity
import PurpleControlCert.BugInjection.Mutants.M03.Disproof
import PurpleControlCert.BugInjection.Mutants.M04.Witness
import PurpleControlCert.BugInjection.Mutants.M04.NonVacuity
import PurpleControlCert.BugInjection.Mutants.M04.Disproof
import PurpleControlCert.BugInjection.Mutants.M05.Witness
import PurpleControlCert.BugInjection.Mutants.M05.NonVacuity
import PurpleControlCert.BugInjection.Mutants.M05.Disproof

/-!
# PurpleControlCert.BugInjection.All

Re-exports all 5 pillar-complete isolated mutants (`M01`–`M05`) and certifies
their simultaneous universal clean-safety, non-vacuity, and buggy disproofs.
-/

namespace PurpleControlCert.BugInjection

open PurpleControlCert.BugInjection.M01
open PurpleControlCert.BugInjection.M02
open PurpleControlCert.BugInjection.M03
open PurpleControlCert.BugInjection.M04
open PurpleControlCert.BugInjection.M05

/-- Master separation pack across all 5 pillar-complete mutants (`M01`–`M05`). -/
theorem bugInjection_five_mutants_all_separated :
    (¬ ∀ g, m01BuggyAdmit g = true → m01Safety g) ∧
    (¬ ∀ cp, m02BuggyAdmit cp = true → m02Safety cp) ∧
    (¬ ∀ cl, m03BuggyAdmit cl = true → m03Safety cl) ∧
    (¬ ∀ ip, m04BuggyAdmit ip = true → m04Safety ip) ∧
    (¬ ∀ e, m05BuggyAdmit e = true → m05Safety e) :=
  ⟨m01_buggy_not_safe, m02_buggy_not_safe, m03_buggy_not_safe, m04_buggy_not_safe, m05_buggy_not_safe⟩

end PurpleControlCert.BugInjection
