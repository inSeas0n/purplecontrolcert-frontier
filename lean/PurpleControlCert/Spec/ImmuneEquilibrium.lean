import Vendor.ConstellationCoreSingle
import PurpleControlCert.Core

/-!
# PurpleControlCert.Spec.ImmuneEquilibrium (Tier-2 Model — Pillar P4)

Tier-2 data structures and executable exact-rational evaluators for:
- `P12`: Biological autoimmune-FPR + escape cost strict improvement
- `P5`: Via Negativa (`AF-9`) subsumption conservation
- `P6`: Expand-Contract (`G7`) advisory calibration dominance
-/

namespace PurpleControlCert.Spec

open ConstellationCore
open ConstellationCore.RatQ

structure ImmuneProfile where
  fprHi : RatQ
  fprLo : RatQ
  leakHi : RatQ
  leakLo : RatQ
  cFp : RatQ
  cFn : RatQ
  fprCap : RatQ

def immuneTotalCost (fpr leak cFp cFn : RatQ) : RatQ :=
  RatQ.add (RatQ.mul fpr cFp) (RatQ.mul leak cFn)

/-- Clean P4/P12 immune gate: enforces FPR ceiling (`<= 2%` cap) plus strict calibration improvement. -/
def evalImmuneCalibration (ip : ImmuneProfile) : Bool :=
  RatQ.bleRat ip.fprLo ip.fprCap &&
    RatQ.bltRat ip.fprLo ip.fprHi &&
    RatQ.bleRat ip.leakLo ip.leakHi &&
    RatQ.bltRat RatQ.zero ip.cFp &&
    RatQ.bleRat RatQ.zero ip.cFn

structure ViaNegativaPlan where
  m : RatQ
  cHeur : RatQ
  cFormal : RatQ
  pHeur : RatQ
  pFormal : RatQ
  loss : RatQ

def evalViaNegativa (vp : ViaNegativaPlan) : Bool :=
  RatQ.bleRat (RatQ.ofNat 2) vp.m &&
    RatQ.bltRat vp.cFormal (RatQ.mul vp.m vp.cHeur) &&
    RatQ.bltRat vp.pFormal vp.pHeur &&
    RatQ.bltRat RatQ.zero vp.loss

structure ExpandContractGate where
  fpr0 : RatQ
  lDisrupt : RatQ
  pBug : RatQ
  lLeak : RatQ

def evalExpandContractAdvisory (ec : ExpandContractGate) : Bool :=
  RatQ.bltRat (RatQ.mul ec.pBug ec.lLeak) (RatQ.mul ec.fpr0 ec.lDisrupt)

end PurpleControlCert.Spec
