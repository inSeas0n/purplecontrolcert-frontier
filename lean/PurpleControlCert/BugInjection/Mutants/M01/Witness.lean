import Vendor.ConstellationCoreSingle
import PurpleControlCert.Spec.StackelbergAdaptive

/-!
# BugInjection Mutant M01 (Pillar P1 — Stackelberg): Witness

Mutant `M01` drops the `c_breach > 0` guard in `evalStackelbergAdmit`, allowing
adversarial sign-flipped `c_breach < 0` configurations where immunization raises
adaptive ASR (`asrAfter > asrBefore`) while passing the residual gap check.
-/

namespace PurpleControlCert.BugInjection.M01

open ConstellationCore
open ConstellationCore.RatQ
open PurpleControlCert.Spec

/-- Safety property required of any admitted Stackelberg immunization proposal. -/
def m01Safety (g : StackelbergGame) : Prop :=
  RatQ.lt (stackelbergExpectedLossAfter g) (stackelbergExpectedLossBefore g) ∧
    RatQ.lt g.asrAfter g.asrBefore

/-- Clean Tier-2 admission guard. -/
def m01CleanAdmit (g : StackelbergGame) : Bool :=
  evalStackelbergAdmit g

/-- Mutated admission guard: drops the `0 < g.cBreach` positivity guard. -/
def m01BuggyAdmit (g : StackelbergGame) : Bool :=
  RatQ.bltRat RatQ.zero g.cImm &&
    RatQ.bltRat g.cImm (RatQ.mul (RatQ.sub g.asrBefore g.asrAfter) g.cBreach)

/-- Concrete adversarial witness: `cBreach = -10`, `asrBefore = 1/10`, `asrAfter = 9/10`, `cImm = 1`. -/
def m01Witness : StackelbergGame :=
  { asrBefore := RatQ.mkQ 1 10
    asrAfter := RatQ.mkQ 9 10
    cBreach := RatQ.ofInt (-10)
    cImm := RatQ.ofNat 1 }

/-- Valid clean-path inhabitant proving `m01CleanAdmit` is non-vacuous. -/
def m01ValidSample : StackelbergGame :=
  { asrBefore := RatQ.mkQ 9 10
    asrAfter := RatQ.mkQ 1 10
    cBreach := RatQ.ofNat 100
    cImm := RatQ.ofNat 10 }

end PurpleControlCert.BugInjection.M01
