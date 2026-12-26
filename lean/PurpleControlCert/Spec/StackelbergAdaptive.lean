import Vendor.ConstellationCoreSingle
import PurpleControlCert.Core

/-!
# PurpleControlCert.Spec.StackelbergAdaptive (Tier-2 Model — Pillar P1)

Tier-2 data structures and executable exact-rational evaluators for:
- `P7`: Stackelberg bi-level adaptive root-class immunization
- `P8`: Adaptive PSSU dominance over static suites (`arXiv:2510.09023`)
- `P17`: Constellation fleet immunization break-even (`AF-7`)
- `P18`: MTTI exposure integral contraction
-/

namespace PurpleControlCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.CertComb

structure StackelbergGame where
  asrBefore : RatQ
  asrAfter : RatQ
  cBreach : RatQ
  cImm : RatQ

def stackelbergExpectedLossAfter (g : StackelbergGame) : RatQ :=
  RatQ.add (RatQ.mul g.asrAfter g.cBreach) g.cImm

def stackelbergExpectedLossBefore (g : StackelbergGame) : RatQ :=
  RatQ.mul g.asrBefore g.cBreach

/-- Clean P7 immunization admission guard (requires `cBreach > 0`, `cImm > 0`, and strict ASR gap). -/
def evalStackelbergAdmit (g : StackelbergGame) : Bool :=
  RatQ.bltRat RatQ.zero g.cBreach &&
    RatQ.bltRat RatQ.zero g.cImm &&
    RatQ.bltRat g.cImm (RatQ.mul (RatQ.sub g.asrBefore g.asrAfter) g.cBreach)

structure PssuConfig where
  pStat : RatQ
  deltaPssu : RatQ
  loss : RatQ

def evalPssuDominates (c : PssuConfig) : Bool :=
  RatQ.bltRat RatQ.zero c.deltaPssu &&
    RatQ.bltRat RatQ.zero c.loss &&
    RatQ.bltRat (RatQ.mul c.pStat c.loss) (RatQ.mul (RatQ.add c.pStat c.deltaPssu) c.loss)

structure FleetImmunizationConfig where
  nFleet : RatQ
  pEsc : RatQ
  lPatch : RatQ
  cGate : RatQ

def evalFleetBreakeven (f : FleetImmunizationConfig) : Bool :=
  RatQ.bltRat RatQ.zero f.pEsc &&
    RatQ.bltRat RatQ.zero f.lPatch &&
    RatQ.bltRat f.cGate (RatQ.mul f.nFleet (RatQ.mul f.pEsc f.lPatch))

structure MttiConfig where
  lam : RatQ
  mttiOld : RatQ
  mttiNew : RatQ

def evalMttiContraction (m : MttiConfig) : Bool :=
  RatQ.bltRat RatQ.zero m.lam &&
    RatQ.bltRat m.mttiNew m.mttiOld

/-- Batch check across a list of Stackelberg immunization proposals via `CertComb.checkAll`. -/
def evalStackelbergBatch (gs : List StackelbergGame) : Bool :=
  checkAll evalStackelbergAdmit gs

end PurpleControlCert.Spec
