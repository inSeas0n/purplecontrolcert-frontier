import Vendor.ConstellationCoreSingle
import PurpleControlCert.Spec.GaloisCoverage

/-!
# BugInjection Mutant M03 (Pillar P3 — Galois Coverage): Witness

Mutant `M03` drops the full 24-threat `CTCM-v2` Galois closure check in
`evalGaloisClosureAdmit`, checking only that at least one control is enabled
and permitting uncovered required threats to leak.
-/

namespace PurpleControlCert.BugInjection.M03

open PurpleControlCert.Spec
open PurpleControlCert.Core

/-- Input bundle for a 24-threat `CTCM-v2` coverage claim. -/
structure GaloisClaim where
  controls : ControlMask24
  required : ThreatMask24

/-- Safety property: every required threat lies in `galoisAlpha24 ctcmV2Rel controls`. -/
def m03Safety (cl : GaloisClaim) : Prop :=
  maskLe24 cl.required (galoisAlpha24 ctcmV2Rel cl.controls)

/-- Clean Tier-2 Galois closure gate. -/
def m03CleanAdmit (cl : GaloisClaim) : Bool :=
  evalGaloisClosureAdmit ctcmV2Rel cl.controls cl.required

/-- Mutated gate: drops full Galois closure and checks only non-empty controls. -/
def m03BuggyAdmit (cl : GaloisClaim) : Bool :=
  pccAnyFin 24 cl.controls

/-- Adversarial witness: only control 0 enabled while all 24 `CTCM-v2` threats are required. -/
def m03Witness : GaloisClaim :=
  { controls := natMaskToFin24 0x000001
    required := fun _ => true }

/-- Valid clean-path inhabitant proving `m03CleanAdmit` is non-vacuous. -/
def m03ValidSample : GaloisClaim :=
  { controls := natMaskToFin24 0xFFFFFF
    required := fun _ => true }

end PurpleControlCert.BugInjection.M03
