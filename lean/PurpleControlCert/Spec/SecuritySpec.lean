import Vendor.ConstellationCoreSingle

/-!
# PurpleControlCert.Spec.SecuritySpec (Tier-1 Normative Specification)

Declarative Pure-`Init` Tier-1 security and control specifications for all 14
quantitative laws (`P5`–`P18`), multi-step `List RatQ` e-process trajectories,
the exact 24-threat `CTCM-v2` Galois lattice (`Fin 24 → Bool`, `FinSum.finSum 24`),
and arbitrary `m`-layer OWASP tool-gateway multiplicative induction.

Imports strictly `Vendor.ConstellationCoreSingle` so the transitive project-owned
Tier-1 import closure equals this file alone (`<= 5.0%` ex-vendor). Every
declaration below is proved in `PurpleControlCert.Proofs.*` and pinned in
`Challenge.lean` and `VerifyAxioms.lean` (`0` orphaned Tier-1 predicates).
-/

namespace PurpleControlCert.Spec

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.FinSum

/-- Tier-1 list product over `RatQ` for multi-step e-processes and `m`-layer gateways. -/
def ratListProd : List RatQ → RatQ
  | [] => RatQ.one
  | x :: xs => RatQ.mul x (ratListProd xs)

/-- Tier-1 `P7`: Stackelberg adaptive immunization strictly cuts expected loss and ASR. -/
def StackelbergImmunizationSpec (asrBefore asrAfter cBreach cImm : RatQ)
    (hc : RatQ.lt RatQ.zero cBreach) : Prop :=
  RatQ.lt RatQ.zero cImm →
  RatQ.lt (RatQ.divPos cImm cBreach hc) (RatQ.sub asrBefore asrAfter) →
  RatQ.lt (RatQ.add (RatQ.mul asrAfter cBreach) cImm) (RatQ.mul asrBefore cBreach) ∧
    RatQ.lt asrAfter asrBefore

/-- Tier-1 `P8`: Adaptive PSSU uplift strictly raises worst-case expected breach loss. -/
def AdaptivePssuDominanceSpec (pStat deltaPssu loss : RatQ) : Prop :=
  RatQ.lt RatQ.zero deltaPssu →
  RatQ.lt RatQ.zero loss →
  RatQ.lt (RatQ.mul pStat loss) (RatQ.mul (RatQ.add pStat deltaPssu) loss)

/-- Tier-1 `P17`: Shared fleet gate (`AF-7`) strictly beats reactive patching past break-even. -/
def FleetBreakevenSpec (nFleet pEsc lPatch cGate : RatQ)
    (hpl : RatQ.lt RatQ.zero (RatQ.mul pEsc lPatch)) : Prop :=
  RatQ.lt (RatQ.divPos cGate (RatQ.mul pEsc lPatch) hpl) nFleet →
  RatQ.lt RatQ.zero (RatQ.sub (RatQ.mul nFleet (RatQ.mul pEsc lPatch)) cGate)

/-- Tier-1 `P18`: Shorter MTTI strictly contracts cumulative attack exposure integral. -/
def MttiExposureSpec (lam mttiOld mttiNew : RatQ) : Prop :=
  RatQ.lt RatQ.zero lam →
  RatQ.lt mttiNew mttiOld →
  RatQ.lt (RatQ.mul lam mttiNew) (RatQ.mul lam mttiOld)

/-- Tier-1 `P9`: Ville optional-stopping anytime-valid false-alarm bound (`1 / E_T <= alpha`). -/
def VilleAnytimeBoundSpec (eVal alpha : RatQ) (he : RatQ.lt RatQ.zero eVal) : Prop :=
  RatQ.le RatQ.one (RatQ.mul eVal alpha) →
  RatQ.le (RatQ.divPos RatQ.one eVal he) alpha ∧ RatQ.lt RatQ.zero alpha

/-- Tier-1 `P10`: Two-sided `TNR` lift strictly improves positive predictive value `PPV`. -/
def TwoSidedTnrPpvLiftSpec (pi tpr tnrBad tnrGood : RatQ)
    (hdBad : RatQ.lt RatQ.zero (RatQ.add (RatQ.mul pi tpr) (RatQ.mul (RatQ.sub RatQ.one pi) (RatQ.sub RatQ.one tnrBad))))
    (hdGood : RatQ.lt RatQ.zero (RatQ.add (RatQ.mul pi tpr) (RatQ.mul (RatQ.sub RatQ.one pi) (RatQ.sub RatQ.one tnrGood)))) : Prop :=
  RatQ.lt RatQ.zero pi →
  RatQ.lt pi RatQ.one →
  RatQ.lt RatQ.zero tpr →
  RatQ.lt tnrBad tnrGood →
  RatQ.le tnrGood RatQ.one →
  RatQ.lt
    (RatQ.divPos (RatQ.mul pi tpr) (RatQ.add (RatQ.mul pi tpr) (RatQ.mul (RatQ.sub RatQ.one pi) (RatQ.sub RatQ.one tnrBad))) hdBad)
    (RatQ.divPos (RatQ.mul pi tpr) (RatQ.add (RatQ.mul pi tpr) (RatQ.mul (RatQ.sub RatQ.one pi) (RatQ.sub RatQ.one tnrGood))) hdGood)

/-- Tier-1 `P16`: Exact-oracle purity strictly dominates contaminated surrogate labels. -/
def ExactOraclePuritySpec (eps cErr gain : RatQ) : Prop :=
  RatQ.lt RatQ.zero eps →
  RatQ.lt RatQ.zero (RatQ.add gain cErr) →
  RatQ.lt (RatQ.sub (RatQ.mul (RatQ.sub RatQ.one eps) gain) (RatQ.mul eps cErr)) gain

/-- Tier-1 `P3`/`P11`: 24-threat `CTCM-v2` Galois adjunction and `FinSum` residual contraction. -/
def GaloisThreatClosureSpec
    (alphaOp gammaOp : (Fin 24 → Bool) → (Fin 24 → Bool))
    (weights : Fin 24 → Int) (covOld covNew : Fin 24 → Bool) : Prop :=
  (∀ C T : Fin 24 → Bool,
    (∀ t : Fin 24, alphaOp C t = true → T t = true) ↔
    (∀ c : Fin 24, C c = true → gammaOp T c = true)) ∧
  ((∀ t : Fin 24, (0 : Int) ≤ weights t) →
    (∀ t : Fin 24, covOld t = true → covNew t = true) →
    (∃ t0 : Fin 24, covOld t0 = false ∧ covNew t0 = true ∧ (0 : Int) < weights t0) →
    finSum 24 (fun t => if covNew t then 0 else weights t) <
      finSum 24 (fun t => if covOld t then 0 else weights t) ∧
    (0 : Int) ≤ finSum 24 (fun t => if covNew t then 0 else weights t))

/-- Tier-1 `P12`: Adaptive immune calibration strictly cuts autoimmune-FPR + escape cost. -/
def ImmuneAutoimmuneCostSpec (fprHi fprLo leakHi leakLo cFp cFn : RatQ) : Prop :=
  RatQ.lt fprLo fprHi →
  RatQ.le leakLo leakHi →
  RatQ.lt RatQ.zero cFp →
  RatQ.le RatQ.zero cFn →
  RatQ.lt (RatQ.add (RatQ.mul fprLo cFp) (RatQ.mul leakLo cFn))
    (RatQ.add (RatQ.mul fprHi cFp) (RatQ.mul leakHi cFn))

/-- Tier-1 `P5`: Via Negativa (`AF-9`) formal subsumption cuts both total risk and surface drag. -/
def ViaNegativaSubsumptionSpec (m cHeur cFormal pHeur pFormal loss : RatQ) : Prop :=
  RatQ.le (RatQ.ofNat 2) m →
  RatQ.lt cFormal (RatQ.mul m cHeur) →
  RatQ.lt pFormal pHeur →
  RatQ.lt RatQ.zero loss →
  RatQ.lt (RatQ.add cFormal (RatQ.mul pFormal loss))
    (RatQ.add (RatQ.mul m cHeur) (RatQ.mul pHeur loss)) ∧
    RatQ.lt cFormal (RatQ.mul m cHeur)

/-- Tier-1 `P6`: Expand-Contract (`G7`) advisory rollout strictly dominates premature blocking. -/
def ExpandContractAdvisorySpec (fpr0 lDisrupt pBug lLeak : RatQ) : Prop :=
  RatQ.lt (RatQ.mul pBug lLeak) (RatQ.mul fpr0 lDisrupt) →
  RatQ.lt (RatQ.sub (RatQ.mul pBug lLeak) (RatQ.mul fpr0 lDisrupt)) RatQ.zero

/-- Tier-1 `P13`: Held-out behavioral probe strictly cuts undetected RSI covert sabotage. -/
def RsiCovertProbeSpec (pInstall pCover pProbe : RatQ) : Prop :=
  RatQ.lt RatQ.zero pInstall →
  RatQ.lt pCover pProbe →
  RatQ.lt (RatQ.mul pInstall (RatQ.sub RatQ.one pProbe))
    (RatQ.mul pInstall (RatQ.sub RatQ.one pCover))

/-- Tier-1 `P14`: Cross-family decorrelation (Law `5D1`) strictly lifts effective verifier count `k_eff`. -/
def CrossFamilyDecorrelationSpec (k rhoCross rhoSame : RatQ)
    (hdCross : RatQ.lt RatQ.zero (RatQ.add RatQ.one (RatQ.mul (RatQ.sub k RatQ.one) rhoCross)))
    (hdSame : RatQ.lt RatQ.zero (RatQ.add RatQ.one (RatQ.mul (RatQ.sub k RatQ.one) rhoSame))) : Prop :=
  RatQ.le (RatQ.ofNat 2) k →
  RatQ.le RatQ.zero rhoCross →
  RatQ.lt rhoCross rhoSame →
  RatQ.lt
    (RatQ.divPos k (RatQ.add RatQ.one (RatQ.mul (RatQ.sub k RatQ.one) rhoSame)) hdSame)
    (RatQ.divPos k (RatQ.add RatQ.one (RatQ.mul (RatQ.sub k RatQ.one) rhoCross)) hdCross)

/-- Tier-1 `P15`: Arbitrary `m`-layer OWASP independent tool gateway strictly cuts composite bypass. -/
def MultiLayerOwaspGatewaySpec (pLlm : RatQ) (layers : List RatQ) : Prop :=
  RatQ.lt RatQ.zero pLlm →
  (∀ p, p ∈ layers → RatQ.le RatQ.zero p ∧ RatQ.le p RatQ.one) →
  (∃ p, p ∈ layers ∧ RatQ.lt p RatQ.one) →
  RatQ.lt (RatQ.mul pLlm (ratListProd layers)) pLlm

end PurpleControlCert.Spec
