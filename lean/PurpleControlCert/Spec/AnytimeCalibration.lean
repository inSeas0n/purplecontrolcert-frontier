import Vendor.ConstellationCoreSingle
import PurpleControlCert.Core

/-!
# PurpleControlCert.Spec.AnytimeCalibration (Tier-2 Model — Pillar P2)

Tier-2 data structures and executable exact-rational evaluators for:
- `P9`: Ville single-step & multi-step `List RatQ` e-process trajectory optional-stopping bound
- `P10`: Two-sided `TNR` recovery strict `PPV` lift under positive base rate
- `P16`: Exact-oracle purity strictly dominating surrogate contamination
-/

namespace PurpleControlCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.CertComb

structure EProcessTrajectory where
  initWealth : RatQ
  factors : List RatQ
  alpha : RatQ

def eProcessValue (tr : EProcessTrajectory) : RatQ :=
  RatQ.mul tr.initWealth (ratListProd tr.factors)

def evalVilleTrajectory (tr : EProcessTrajectory) : Bool :=
  RatQ.bltRat RatQ.zero tr.initWealth &&
    checkAll (fun f => RatQ.bltRat RatQ.zero f) tr.factors &&
    RatQ.bleRat RatQ.one (RatQ.mul (eProcessValue tr) tr.alpha)

def evalSupermartingaleFactors (tr : EProcessTrajectory) : Bool :=
  RatQ.bleRat RatQ.zero tr.initWealth &&
    checkAll (fun f => RatQ.bleRat RatQ.zero f && RatQ.bleRat f RatQ.one) tr.factors

structure ConfusionProfile where
  pi : RatQ
  tpr : RatQ
  tnrBad : RatQ
  tnrGood : RatQ

def ppvNum (pi tpr : RatQ) : RatQ :=
  RatQ.mul pi tpr

def ppvDen (pi tpr tnr : RatQ) : RatQ :=
  RatQ.add (RatQ.mul pi tpr) (RatQ.mul (RatQ.sub RatQ.one pi) (RatQ.sub RatQ.one tnr))

/-- Clean P10 calibration gate enforcing positive base rate, positive TPR, and strict two-sided TNR lift. -/
def evalTwoSidedTnrLift (cp : ConfusionProfile) : Bool :=
  RatQ.bltRat RatQ.zero cp.pi &&
    RatQ.bltRat cp.pi RatQ.one &&
    RatQ.bltRat RatQ.zero cp.tpr &&
    RatQ.bltRat RatQ.zero cp.tnrGood &&
    RatQ.bltRat cp.tnrBad cp.tnrGood &&
    RatQ.bleRat cp.tnrGood RatQ.one

structure OraclePurityConfig where
  eps : RatQ
  cErr : RatQ
  gain : RatQ

def contaminatedValue (cfg : OraclePurityConfig) : RatQ :=
  RatQ.sub (RatQ.mul (RatQ.sub RatQ.one cfg.eps) cfg.gain) (RatQ.mul cfg.eps cfg.cErr)

def evalOraclePurity (cfg : OraclePurityConfig) : Bool :=
  RatQ.bltRat RatQ.zero cfg.eps &&
    RatQ.bltRat RatQ.zero (RatQ.add cfg.gain cfg.cErr)

end PurpleControlCert.Spec
