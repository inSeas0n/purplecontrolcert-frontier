import Vendor.ConstellationCoreSingle
import PurpleControlCert.Core

/-!
# PurpleControlCert.Spec.RsiControlDecorrelation (Tier-2 Model — Pillar P5)

Tier-2 data structures and executable exact-rational evaluators for:
- `P13`: Held-out behavioral probe vs cover-only RSI covert-sabotage blindness (`arXiv:2610.27735`)
- `P14`: Cross-family monitor decorrelation (`Law 5D1`, `k_eff = k / (1 + (k - 1) * rho)`)
- `P15`: Arbitrary `m`-layer multiplicative OWASP tool-gateway induction (specializing to 4 layers)
-/

namespace PurpleControlCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.CertComb

structure RsiControlConfig where
  pInstall : RatQ
  pCover : RatQ
  pProbe : RatQ

def undetectedSabotage (pInstall pDetect : RatQ) : RatQ :=
  RatQ.mul pInstall (RatQ.sub RatQ.one pDetect)

def evalRsiProbeDominance (cfg : RsiControlConfig) : Bool :=
  RatQ.bltRat RatQ.zero cfg.pInstall &&
    RatQ.bltRat cfg.pCover cfg.pProbe

structure CrossFamilyEnsemble where
  k : RatQ
  rhoCross : RatQ
  rhoSame : RatQ

def kEffDen (k rho : RatQ) : RatQ :=
  RatQ.add RatQ.one (RatQ.mul (RatQ.sub k RatQ.one) rho)

/-- Clean P14 Law-`5D1` gate: enforces `k >= 2`, `0 <= rhoCross < rhoSame <= 1`. -/
def evalCrossFamilyDecorrelation (e : CrossFamilyEnsemble) : Bool :=
  RatQ.bleRat (RatQ.ofNat 2) e.k &&
    RatQ.bleRat RatQ.zero e.rhoCross &&
    RatQ.bltRat e.rhoCross e.rhoSame &&
    RatQ.bleRat e.rhoSame RatQ.one

structure OwaspGatewayStack where
  pLlm : RatQ
  layers : List RatQ

def compositeBypass (st : OwaspGatewayStack) : RatQ :=
  RatQ.mul st.pLlm (ratListProd st.layers)

def evalOwaspGatewayStack (st : OwaspGatewayStack) : Bool :=
  RatQ.bltRat RatQ.zero st.pLlm &&
    checkAll (fun p => RatQ.bleRat RatQ.zero p && RatQ.bleRat p RatQ.one) st.layers &&
    PurpleControlCert.Core.pccCheckAny (fun p => RatQ.bltRat p RatQ.one) st.layers

end PurpleControlCert.Spec
