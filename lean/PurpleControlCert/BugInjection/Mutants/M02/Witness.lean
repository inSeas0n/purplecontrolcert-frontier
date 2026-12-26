import Vendor.ConstellationCoreSingle
import PurpleControlCert.Spec.AnytimeCalibration

/-!
# BugInjection Mutant M02 (Pillar P2 — Calibration): Witness

Mutant `M02` drops two-sided `TNR` checks (`0 < tnrGood` and `tnrBad < tnrGood`)
in `evalTwoSidedTnrLift`, permitting `TNR = 0` one-sided precision collapse.
-/

namespace PurpleControlCert.BugInjection.M02

open ConstellationCore
open ConstellationCore.RatQ
open PurpleControlCert.Spec

/-- Safety property required of any admitted two-sided calibration profile. -/
def m02Safety (cp : ConfusionProfile) : Prop :=
  RatQ.lt RatQ.zero cp.tnrGood ∧
    RatQ.lt cp.tnrBad cp.tnrGood ∧
    RatQ.lt (ppvDen cp.pi cp.tpr cp.tnrGood) (ppvDen cp.pi cp.tpr cp.tnrBad)

/-- Clean Tier-2 two-sided TNR guard. -/
def m02CleanAdmit (cp : ConfusionProfile) : Bool :=
  evalTwoSidedTnrLift cp

/-- Mutated guard: one-sided TPR-only check permitting `TNR = 0` collapse. -/
def m02BuggyAdmit (cp : ConfusionProfile) : Bool :=
  RatQ.bltRat RatQ.zero cp.pi &&
    RatQ.bltRat cp.pi RatQ.one &&
    RatQ.bltRat RatQ.zero cp.tpr &&
    RatQ.bleRat cp.tnrGood RatQ.one

/-- Concrete adversarial witness: `TPR = 1` with collapsed `tnrBad = tnrGood = 0`. -/
def m02Witness : ConfusionProfile :=
  { pi := RatQ.mkQ 1 5
    tpr := RatQ.one
    tnrBad := RatQ.zero
    tnrGood := RatQ.zero }

/-- Valid clean-path inhabitant proving `m02CleanAdmit` is non-vacuous. -/
def m02ValidSample : ConfusionProfile :=
  { pi := RatQ.mkQ 1 5
    tpr := RatQ.mkQ 9 10
    tnrBad := RatQ.mkQ 1 10
    tnrGood := RatQ.mkQ 9 10 }

end PurpleControlCert.BugInjection.M02
