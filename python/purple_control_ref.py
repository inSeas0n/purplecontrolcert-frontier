#!/usr/bin/env python3
"""Zero-dependency exact-rational reference engine for PurpleControlCert (P1-P5, Laws P5-P18).

Mirrors `lean/PurpleControlCert/Spec/*.lean` bit-for-bit using Python stdlib
`fractions.Fraction` with fail-closed `math.isfinite` and non-boolean input gates.
"""

from __future__ import annotations

import math
from collections.abc import Iterable, Mapping, Sequence
from fractions import Fraction
from typing import Any

CTCM24_COUNT = 24
CTCM24_FULL_MASK = (1 << CTCM24_COUNT) - 1


def to_fraction(val: int | float | str | Fraction | Mapping[str, Any]) -> Fraction:
    """Convert numeric or `{num, den}` dict to exact `Fraction`, failing closed on bool/non-finite/zero-den."""
    if isinstance(val, bool):
        raise TypeError("boolean value is not a valid rational input")
    if isinstance(val, Fraction):
        return val
    if isinstance(val, int):
        return Fraction(val, 1)
    if isinstance(val, float):
        if not math.isfinite(val):
            raise ValueError(f"non-finite float rejected: {val!r}")
        return Fraction(val)
    if isinstance(val, str):
        return Fraction(val.strip())
    if isinstance(val, Mapping):
        if "num" not in val or "den" not in val:
            raise ValueError(f"rational mapping requires 'num' and 'den', got {list(val.keys())}")
        num = val["num"]
        den = val["den"]
        if isinstance(num, bool) or isinstance(den, bool) or not isinstance(num, int) or not isinstance(den, int):
            raise TypeError("rational mapping num/den must be exact integers")
        if den <= 0:
            raise ValueError(f"rational denominator must be > 0, got {den}")
        return Fraction(num, den)
    raise TypeError(f"unsupported rational input type: {type(val).__name__}")


def rat_to_dict(q: Fraction) -> dict[str, int]:
    """Serialize an exact `Fraction` to canonical reduced `{"num": int, "den": int}`."""
    return {"num": q.numerator, "den": q.denominator}


def rat_list_prod(xs: Sequence[Fraction]) -> Fraction:
    """Exact rational list product matching `PurpleControlCert.Spec.ratListProd`."""
    acc = Fraction(1, 1)
    for x in xs:
        acc *= x
    return acc


# ---------------------------------------------------------------------------
# Pillar P1: Stackelberg Adaptive Immunization (P7), PSSU (P8), AF-7 (P17), MTTI (P18)
# ---------------------------------------------------------------------------


def stackelberg_expected_losses(
    asr_before: Fraction,
    asr_after: Fraction,
    c_breach: Fraction,
    c_imm: Fraction,
) -> tuple[Fraction, Fraction]:
    """Return `(loss_before, loss_after)` matching `stackelbergExpectedLossBefore/After`."""
    loss_before = asr_before * c_breach
    loss_after = asr_after * c_breach + c_imm
    return loss_before, loss_after


def eval_stackelberg_admit(
    asr_before: Fraction,
    asr_after: Fraction,
    c_breach: Fraction,
    c_imm: Fraction,
) -> bool:
    """Clean P7 Stackelberg admission guard (mirrors `evalStackelbergAdmit`)."""
    breach_pos = c_breach > 0
    imm_pos = c_imm > 0
    gap_beats_cost = c_imm < (asr_before - asr_after) * c_breach
    return bool(breach_pos and imm_pos and gap_beats_cost)


def eval_pssu_dominates(
    p_stat: Fraction,
    delta_pssu: Fraction,
    loss: Fraction,
) -> tuple[bool, Fraction, Fraction]:
    """Clean P8 adaptive PSSU dominance evaluator (mirrors `evalPssuDominates`)."""
    static_loss = p_stat * loss
    adaptive_loss = (p_stat + delta_pssu) * loss
    admitted = bool(delta_pssu > 0 and loss > 0 and static_loss < adaptive_loss)
    return admitted, static_loss, adaptive_loss


def eval_fleet_breakeven(
    n_fleet: Fraction,
    p_esc: Fraction,
    l_patch: Fraction,
    c_gate: Fraction,
) -> tuple[bool, Fraction]:
    """Clean P17 fleet AF-7 break-even evaluator (mirrors `evalFleetBreakeven`)."""
    net_savings = n_fleet * (p_esc * l_patch) - c_gate
    admitted = bool(p_esc > 0 and l_patch > 0 and c_gate < n_fleet * (p_esc * l_patch))
    return admitted, net_savings


def eval_mtti_contraction(
    lam: Fraction,
    mtti_old: Fraction,
    mtti_new: Fraction,
) -> tuple[bool, Fraction, Fraction]:
    """Clean P18 MTTI exposure contraction evaluator (mirrors `evalMttiContraction`)."""
    exposure_old = lam * mtti_old
    exposure_new = lam * mtti_new
    admitted = bool(lam > 0 and mtti_new < mtti_old)
    return admitted, exposure_old, exposure_new


# ---------------------------------------------------------------------------
# Pillar P2: Multi-Step Ville e-Process (P9), Two-Sided TNR Lift (P10), Oracle Purity (P16)
# ---------------------------------------------------------------------------


def eval_ville_trajectory(
    init_wealth: Fraction,
    factors: Sequence[Fraction],
    alpha: Fraction,
) -> tuple[bool, Fraction, Fraction]:
    """Clean P9 multi-step e-process Ville stopping evaluator (mirrors `evalVilleTrajectory`)."""
    e_val = init_wealth * rat_list_prod(factors)
    e_times_alpha = e_val * alpha
    all_pos = all(f > 0 for f in factors)
    admitted = bool(init_wealth > 0 and all_pos and e_times_alpha >= 1)
    return admitted, e_val, e_times_alpha


def eval_supermartingale_factors(
    init_wealth: Fraction,
    factors: Sequence[Fraction],
) -> bool:
    """Supermartingale factor check matching `evalSupermartingaleFactors`."""
    return bool(init_wealth >= 0 and all(0 <= f <= 1 for f in factors))


def ppv_den(pi: Fraction, tpr: Fraction, tnr: Fraction) -> Fraction:
    """PPV denominator `pi * tpr + (1 - pi) * (1 - tnr)`."""
    return pi * tpr + (Fraction(1, 1) - pi) * (Fraction(1, 1) - tnr)


def ppv_exact(pi: Fraction, tpr: Fraction, tnr: Fraction) -> Fraction:
    """Exact rational positive predictive value `PPV`."""
    den = ppv_den(pi, tpr, tnr)
    if den <= 0:
        raise ValueError("PPV denominator must be strictly positive")
    return (pi * tpr) / den


def eval_two_sided_tnr_lift(
    pi: Fraction,
    tpr: Fraction,
    tnr_bad: Fraction,
    tnr_good: Fraction,
) -> bool:
    """Clean P10 two-sided TNR lift guard (mirrors `evalTwoSidedTnrLift`)."""
    base_ok = 0 < pi < 1 and tpr > 0
    tnr_two_sided_ok = tnr_good > 0 and tnr_bad < tnr_good
    tnr_upper_ok = tnr_good <= 1
    return bool(base_ok and tnr_two_sided_ok and tnr_upper_ok)


def eval_oracle_purity(
    eps: Fraction,
    c_err: Fraction,
    gain: Fraction,
) -> tuple[bool, Fraction]:
    """Clean P16 exact-oracle purity evaluator (mirrors `evalOraclePurity`)."""
    contam_val = (Fraction(1, 1) - eps) * gain - eps * c_err
    admitted = bool(eps > 0 and (gain + c_err) > 0)
    return admitted, contam_val


# ---------------------------------------------------------------------------
# Pillar P3: 24-Threat CTCM-v2 Galois Lattice (P3 / P11)
# ---------------------------------------------------------------------------


def _require_mask24(mask: int) -> int:
    if isinstance(mask, bool) or not isinstance(mask, int) or mask < 0 or mask > CTCM24_FULL_MASK:
        raise ValueError(f"24-bit CTCM-v2 mask must be an int in [0, 0xFFFFFF], got {mask!r}")
    return mask


def ctcm_v2_rel(c: int, t: int) -> bool:
    """Canonical 24x24 CTCM-v2 relation matching `PurpleControlCert.Spec.ctcmV2Rel`."""
    return (c == t) or (c == 0 and t == 4) or (c == 8 and t == 9)


def galois_alpha24(controls_mask: int) -> int:
    """Lower adjoint `alpha(C)`: 24-bit bitmask of threats covered by `controls_mask`."""
    cm = _require_mask24(controls_mask)
    out = 0
    for t in range(CTCM24_COUNT):
        if any(((cm >> c) & 1) == 1 and ctcm_v2_rel(c, t) for c in range(CTCM24_COUNT)):
            out |= 1 << t
    return out


def galois_gamma24(threats_mask: int) -> int:
    """Upper adjoint `gamma(T)`: 24-bit bitmask of controls whose footprint lies inside `threats_mask`."""
    tm = _require_mask24(threats_mask)
    out = 0
    for c in range(CTCM24_COUNT):
        if all((not ctcm_v2_rel(c, t)) or (((tm >> t) & 1) == 1) for t in range(CTCM24_COUNT)):
            out |= 1 << c
    return out


def residual_surface24(covered_mask: int, weights: Sequence[int] | None = None) -> tuple[int, int]:
    """Return `(residual_threats, covered_threats)` matching `FinSum.finSum 24`."""
    cm = _require_mask24(covered_mask)
    ws = list(weights) if weights is not None else [1] * CTCM24_COUNT
    if len(ws) != CTCM24_COUNT:
        raise ValueError(f"weights must have length {CTCM24_COUNT}, got {len(ws)}")
    covered = sum(ws[t] for t in range(CTCM24_COUNT) if ((cm >> t) & 1) == 1)
    residual = sum(ws[t] for t in range(CTCM24_COUNT) if ((cm >> t) & 1) == 0)
    return residual, covered


def eval_galois_closure_admit(controls_mask: int, required_mask: int) -> bool:
    """Clean P3 24-threat CTCM-v2 Galois closure gate (mirrors `evalGaloisClosureAdmit`)."""
    cm = _require_mask24(controls_mask)
    rm = _require_mask24(required_mask)
    covered = galois_alpha24(cm)
    return (rm & ~covered) == 0


# ---------------------------------------------------------------------------
# Pillar P4: Immune Equilibrium (P12), Via Negativa (P5), Expand-Contract (P6)
# ---------------------------------------------------------------------------


def immune_total_cost(fpr: Fraction, leak: Fraction, c_fp: Fraction, c_fn: Fraction) -> Fraction:
    """Total immune autoimmune-FPR + escape cost."""
    return fpr * c_fp + leak * c_fn


def eval_immune_calibration(
    fpr_hi: Fraction,
    fpr_lo: Fraction,
    leak_hi: Fraction,
    leak_lo: Fraction,
    c_fp: Fraction,
    c_fn: Fraction,
    fpr_cap: Fraction,
) -> bool:
    """Clean P4/P12 autoimmune-FPR calibration guard (mirrors `evalImmuneCalibration`)."""
    cap_ok = fpr_lo <= fpr_cap
    improved_ok = fpr_lo < fpr_hi and leak_lo <= leak_hi and c_fp > 0 and c_fn >= 0
    return bool(cap_ok and improved_ok)


def eval_via_negativa(
    m: Fraction,
    c_heur: Fraction,
    c_formal: Fraction,
    p_heur: Fraction,
    p_formal: Fraction,
    loss: Fraction,
) -> bool:
    """Clean P5 Via Negativa subsumption guard (mirrors `evalViaNegativa`)."""
    return bool(m >= 2 and c_formal < m * c_heur and p_formal < p_heur and loss > 0)


def eval_expand_contract_advisory(
    fpr0: Fraction,
    l_disrupt: Fraction,
    p_bug: Fraction,
    l_leak: Fraction,
) -> bool:
    """Clean P6 Expand-Contract advisory calibration guard (mirrors `evalExpandContractAdvisory`)."""
    return bool(p_bug * l_leak < fpr0 * l_disrupt)


# ---------------------------------------------------------------------------
# Pillar P5: RSI Covert Sabotage (P13), Law 5D1 Decorrelation (P14), m-Layer OWASP (P15)
# ---------------------------------------------------------------------------


def eval_rsi_probe_dominance(
    p_install: Fraction,
    p_cover: Fraction,
    p_probe: Fraction,
) -> tuple[bool, Fraction, Fraction]:
    """Clean P13 RSI held-out probe dominance evaluator."""
    undet_cover = p_install * (Fraction(1, 1) - p_cover)
    undet_probe = p_install * (Fraction(1, 1) - p_probe)
    admitted = bool(p_install > 0 and p_cover < p_probe)
    return admitted, undet_cover, undet_probe


def k_eff_exact(k: Fraction, rho: Fraction) -> Fraction:
    """Exact Law-5D1 effective verifier count `k / (1 + (k - 1) * rho)`."""
    den = Fraction(1, 1) + (k - Fraction(1, 1)) * rho
    if den <= 0:
        raise ValueError("k_eff denominator must be strictly positive")
    return k / den


def eval_cross_family_decorrelation(
    k: Fraction,
    rho_cross: Fraction,
    rho_same: Fraction,
) -> bool:
    """Clean P14 Law-5D1 cross-family decorrelation guard (mirrors `evalCrossFamilyDecorrelation`)."""
    k_ok = k >= 2
    rho_nonneg = rho_cross >= 0
    strict_decorr = rho_cross < rho_same
    rho_upper = rho_same <= 1
    return bool(k_ok and rho_nonneg and strict_decorr and rho_upper)


def eval_owasp_gateway_stack(
    p_llm: Fraction,
    layers: Sequence[Fraction],
) -> tuple[bool, Fraction]:
    """Clean P15 arbitrary m-layer OWASP gateway evaluator (mirrors `evalOwaspGatewayStack`)."""
    comp = p_llm * rat_list_prod(layers)
    all_unit = all(0 <= p <= 1 for p in layers)
    has_strict = any(p < 1 for p in layers)
    admitted = bool(p_llm > 0 and all_unit and has_strict)
    return admitted, comp


# ---------------------------------------------------------------------------
# Unified Golden-Vector Dispatcher
# ---------------------------------------------------------------------------


def evaluate_golden_vector(vec: Mapping[str, Any]) -> tuple[bool, dict[str, Any]]:
    """Evaluate one Lean-emitted golden vector row and return `(verdict, exact_metric_dict)`."""
    family = str(vec["family"])
    params = vec["params"]
    if not isinstance(params, Mapping):
        raise TypeError("vector 'params' must be a mapping")

    if family == "p1_stackelberg":
        ab = to_fraction(params["asr_before"])
        aa = to_fraction(params["asr_after"])
        cb = to_fraction(params["c_breach"])
        ci = to_fraction(params["c_imm"])
        verdict = eval_stackelberg_admit(ab, aa, cb, ci)
        lb, la = stackelberg_expected_losses(ab, aa, cb, ci)
        return verdict, {"loss_before": rat_to_dict(lb), "loss_after": rat_to_dict(la)}

    if family == "p1_pssu":
        ps = to_fraction(params["p_stat"])
        dp = to_fraction(params["delta_pssu"])
        ls = to_fraction(params["loss"])
        verdict, sl, al = eval_pssu_dominates(ps, dp, ls)
        return verdict, {"static_loss": rat_to_dict(sl), "adaptive_loss": rat_to_dict(al)}

    if family == "p1_fleet_af7":
        nf = to_fraction(params["n_fleet"])
        pe = to_fraction(params["p_esc"])
        lp = to_fraction(params["l_patch"])
        cg = to_fraction(params["c_gate"])
        verdict, net = eval_fleet_breakeven(nf, pe, lp, cg)
        return verdict, {"net_savings": rat_to_dict(net)}

    if family == "p1_mtti":
        lam = to_fraction(params["lam"])
        mo = to_fraction(params["mtti_old"])
        mn = to_fraction(params["mtti_new"])
        verdict, eo, en = eval_mtti_contraction(lam, mo, mn)
        return verdict, {"exposure_old": rat_to_dict(eo), "exposure_new": rat_to_dict(en)}

    if family == "p2_ville_trajectory":
        iw = to_fraction(params["init_wealth"])
        facs = [to_fraction(x) for x in params["factors"]]
        al = to_fraction(params["alpha"])
        verdict, ev, ea = eval_ville_trajectory(iw, facs, al)
        return verdict, {"e_value": rat_to_dict(ev), "e_times_alpha": rat_to_dict(ea)}

    if family == "p2_tnr_ppv_lift":
        pi = to_fraction(params["pi"])
        tpr = to_fraction(params["tpr"])
        tb = to_fraction(params["tnr_bad"])
        tg = to_fraction(params["tnr_good"])
        verdict = eval_two_sided_tnr_lift(pi, tpr, tb, tg)
        return verdict, {
            "ppv_den_bad": rat_to_dict(ppv_den(pi, tpr, tb)),
            "ppv_den_good": rat_to_dict(ppv_den(pi, tpr, tg)),
        }

    if family == "p2_oracle_purity":
        eps = to_fraction(params["eps"])
        ce = to_fraction(params["c_err"])
        gn = to_fraction(params["gain"])
        verdict, cv = eval_oracle_purity(eps, ce, gn)
        return verdict, {"contaminated_value": rat_to_dict(cv), "pure_gain": rat_to_dict(gn)}

    if family == "p3_galois_ctcm24":
        cm = _require_mask24(params["controls_mask"])
        rm = _require_mask24(params["required_mask"])
        verdict = eval_galois_closure_admit(cm, rm)
        cov = galois_alpha24(cm)
        res, cov_cnt = residual_surface24(cov)
        return verdict, {"residual_threats": res, "covered_threats": cov_cnt}

    if family == "p4_immune_calibration":
        fh = to_fraction(params["fpr_hi"])
        fl = to_fraction(params["fpr_lo"])
        lh = to_fraction(params["leak_hi"])
        ll = to_fraction(params["leak_lo"])
        cf = to_fraction(params["c_fp"])
        cn = to_fraction(params["c_fn"])
        fc = to_fraction(params["fpr_cap"])
        verdict = eval_immune_calibration(fh, fl, lh, ll, cf, cn, fc)
        return verdict, {
            "cost_lo": rat_to_dict(immune_total_cost(fl, ll, cf, cn)),
            "cost_hi": rat_to_dict(immune_total_cost(fh, lh, cf, cn)),
        }

    if family == "p5_owasp_gateway":
        pl = to_fraction(params["p_llm"])
        lys = [to_fraction(x) for x in params["layers"]]
        verdict, comp = eval_owasp_gateway_stack(pl, lys)
        return verdict, {"composite_bypass": rat_to_dict(comp), "layer_count": len(lys)}

    raise ValueError(f"unknown golden vector family: {family!r}")


def exact_metric_drift(expected_metric: Mapping[str, Any], observed_metric: Mapping[str, Any]) -> Fraction:
    """Compute maximum exact rational absolute drift across all keys of two metric dicts."""
    exp_keys = set(expected_metric.keys())
    obs_keys = set(observed_metric.keys())
    if exp_keys != obs_keys:
        raise ValueError(f"metric key mismatch: expected {sorted(exp_keys)}, got {sorted(obs_keys)}")
    max_drift = Fraction(0, 1)
    for k in sorted(exp_keys):
        ev = expected_metric[k]
        ov = observed_metric[k]
        diff = abs(to_fraction(ev) - to_fraction(ov))
        if diff > max_drift:
            max_drift = diff
    return max_drift


def exact_binary_pearson_r(xs: Iterable[int], ys: Iterable[int]) -> float:
    """Exact integer Pearson r on binary vectors (short-circuits exact 1.0 without ULP drift)."""
    xv = [int(v) for v in xs]
    yv = [int(v) for v in ys]
    n = len(xv)
    if n == 0 or n != len(yv):
        return 0.0
    sx = sum(xv)
    sy = sum(yv)
    num = sum((n * x - sx) * (n * y - sy) for x, y in zip(xv, yv, strict=True))
    dx_sq = sum((n * x - sx) ** 2 for x in xv)
    dy_sq = sum((n * y - sy) ** 2 for y in yv)
    if dx_sq == 0 or dy_sq == 0:
        return 0.0
    if num > 0 and num * num == dx_sq * dy_sq:
        return 1.0
    if num < 0 and num * num == dx_sq * dy_sq:
        return -1.0
    return float(num) / math.sqrt(float(dx_sq) * float(dy_sq))
