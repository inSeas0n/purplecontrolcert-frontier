import Vendor.ConstellationCoreSingle
import PurpleControlCert.Spec.ImmuneEquilibrium

/-!
# BugInjection Mutant M04 (Pillar P4 — Immune Equilibrium): Witness

Mutant `M04` relaxes the autoimmune-FPR ceiling guard (`fprLo <= fprCap`) in
`evalImmuneCalibration`, permitting disruptive high-FPR blocking (`20% > 2%`).
-/

namespace PurpleControlCert.BugInjection.M04

open ConstellationCore
open ConstellationCore.RatQ
open PurpleControlCert.Spec

/-- Safety property: calibrated FPR obeys the ceiling cap AND total cost strictly drops. -/
def m04Safety (ip : ImmuneProfile) : Prop :=
  RatQ.le ip.fprLo ip.fprCap ∧
    RatQ.lt (immuneTotalCost ip.fprLo ip.leakLo ip.cFp ip.cFn)
      (immuneTotalCost ip.fprHi ip.leakHi ip.cFp ip.cFn)

/-- Clean Tier-2 immune calibration guard. -/
def m04CleanAdmit (ip : ImmuneProfile) : Bool :=
  evalImmuneCalibration ip

/-- Mutated guard: drops `RatQ.bleRat ip.fprLo ip.fprCap` ceiling check. -/
def m04BuggyAdmit (ip : ImmuneProfile) : Bool :=
  RatQ.bltRat ip.fprLo ip.fprHi &&
    RatQ.bleRat ip.leakLo ip.leakHi &&
    RatQ.bltRat RatQ.zero ip.cFp &&
    RatQ.bleRat RatQ.zero ip.cFn

/-- Concrete adversarial witness: `fprLo = 20% > 2% = fprCap` (10x autoimmune cap breach). -/
def m04Witness : ImmuneProfile :=
  { fprHi := RatQ.mkQ 1 2
    fprLo := RatQ.mkQ 1 5
    leakHi := RatQ.mkQ 1 10
    leakLo := RatQ.mkQ 1 20
    cFp := RatQ.ofNat 40
    cFn := RatQ.ofNat 100
    fprCap := RatQ.mkQ 1 50 }

/-- Valid clean-path inhabitant proving `m04CleanAdmit` is non-vacuous. -/
def m04ValidSample : ImmuneProfile :=
  { fprHi := RatQ.mkQ 1 10
    fprLo := RatQ.mkQ 1 100
    leakHi := RatQ.mkQ 1 20
    leakLo := RatQ.mkQ 1 50
    cFp := RatQ.ofNat 40
    cFn := RatQ.ofNat 100
    fprCap := RatQ.mkQ 1 50 }

end PurpleControlCert.BugInjection.M04
