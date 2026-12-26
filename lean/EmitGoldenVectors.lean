import PurpleControlCert

/-!
# EmitGoldenVectors.lean

Emits 160 balanced accept+reject exact-rational golden vectors (10 families x 16
vectors = 80 accept + 80 reject, all unique parameter payloads) using
`ConstellationCore.WireJson` into `../artifacts/golden_vectors.json` or `--stdout`.
-/

open ConstellationCore
open ConstellationCore.RatQ
open ConstellationCore.WireJson
open PurpleControlCert.Spec

private def q (n : Int) (d : Nat) (hd : 0 < d := by decide) : RatQ :=
  RatQ.mkQ n d hd

private def jRat (r : RatQ) : String :=
  let rr := RatQ.reduce r
  jObj [jField "num" (jInt rr.num), jField "den" (jNat rr.den)]

private def jRatList (rs : List RatQ) : String :=
  jArr (rs.map jRat)

private def mkVectorJson (vid family label : String) (expected : Bool)
    (paramsJson metricJson : String) : String :=
  jObj [
    jField "id" (jStr vid),
    jField "family" (jStr family),
    jField "label" (jStr label),
    jField "expected" (jBool expected),
    jField "params" paramsJson,
    jField "expected_metric" metricJson
  ]

/-! ## Family 1: P1 Stackelberg Adaptive Immunization (`P7`, 8 accept + 8 reject) -/

private def stackelbergCases : List (String × StackelbergGame) := [
  ("p1_s01_accept", { asrBefore := q 9 10, asrAfter := q 1 10, cBreach := q 100 1, cImm := q 10 1 }),
  ("p1_s02_accept", { asrBefore := q 4 5,  asrAfter := q 1 5,  cBreach := q 50 1,  cImm := q 5 1 }),
  ("p1_s03_accept", { asrBefore := q 3 4,  asrAfter := q 1 4,  cBreach := q 40 1,  cImm := q 8 1 }),
  ("p1_s04_accept", { asrBefore := q 7 10, asrAfter := q 1 10, cBreach := q 25 1,  cImm := q 3 1 }),
  ("p1_s05_accept", { asrBefore := q 19 20, asrAfter := q 1 20, cBreach := q 120 1, cImm := q 15 1 }),
  ("p1_s06_accept", { asrBefore := q 2 3,  asrAfter := q 1 6,  cBreach := q 60 1,  cImm := q 12 1 }),
  ("p1_s07_accept", { asrBefore := q 5 8,  asrAfter := q 1 8,  cBreach := q 80 1,  cImm := q 20 1 }),
  ("p1_s08_accept", { asrBefore := q 11 20, asrAfter := q 1 20, cBreach := q 90 1, cImm := q 9 1 }),
  ("p1_s09_reject_zero_breach",   { asrBefore := q 9 10, asrAfter := q 1 10, cBreach := q 0 1, cImm := q 10 1 }),
  ("p1_s10_reject_neg_breach",    { asrBefore := q 1 10, asrAfter := q 9 10, cBreach := q (-10) 1, cImm := q 1 1 }),
  ("p1_s11_reject_zero_imm",      { asrBefore := q 9 10, asrAfter := q 1 10, cBreach := q 100 1, cImm := q 0 1 }),
  ("p1_s12_reject_exact_tie",     { asrBefore := q 1 2,  asrAfter := q 2 5,  cBreach := q 100 1, cImm := q 10 1 }),
  ("p1_s13_reject_small_gap",     { asrBefore := q 1 2,  asrAfter := q 9 20, cBreach := q 100 1, cImm := q 10 1 }),
  ("p1_s14_reject_equal_asr",     { asrBefore := q 3 5,  asrAfter := q 3 5,  cBreach := q 50 1,  cImm := q 2 1 }),
  ("p1_s15_reject_worse_asr",     { asrBefore := q 1 5,  asrAfter := q 2 5,  cBreach := q 75 1,  cImm := q 5 1 }),
  ("p1_s16_reject_costly_imm",    { asrBefore := q 4 5,  asrAfter := q 3 5,  cBreach := q 30 1,  cImm := q 9 1 })
]

private def emitStackelberg : List String :=
  stackelbergCases.map fun (lbl, g) =>
    let exp := evalStackelbergAdmit g
    let params := jObj [
      jField "asr_before" (jRat g.asrBefore),
      jField "asr_after" (jRat g.asrAfter),
      jField "c_breach" (jRat g.cBreach),
      jField "c_imm" (jRat g.cImm)
    ]
    let metric := jObj [
      jField "loss_before" (jRat (stackelbergExpectedLossBefore g)),
      jField "loss_after" (jRat (stackelbergExpectedLossAfter g))
    ]
    mkVectorJson lbl "p1_stackelberg" lbl exp params metric

/-! ## Family 2: P1 Adaptive PSSU Dominance (`P8`, 8 accept + 8 reject) -/

private def pssuCases : List (String × PssuConfig) := [
  ("p1_pssu01_accept", { pStat := q 1 50, deltaPssu := q 4 5,  loss := q 100 1 }),
  ("p1_pssu02_accept", { pStat := q 1 20, deltaPssu := q 1 2,  loss := q 40 1 }),
  ("p1_pssu03_accept", { pStat := q 0 1,  deltaPssu := q 1 10, loss := q 25 1 }),
  ("p1_pssu04_accept", { pStat := q 1 10, deltaPssu := q 3 10, loss := q 15 1 }),
  ("p1_pssu05_accept", { pStat := q 1 4,  deltaPssu := q 1 4,  loss := q 80 1 }),
  ("p1_pssu06_accept", { pStat := q 1 100, deltaPssu := q 9 10, loss := q 200 1 }),
  ("p1_pssu07_accept", { pStat := q 3 20, deltaPssu := q 7 20, loss := q 60 1 }),
  ("p1_pssu08_accept", { pStat := q 2 5,  deltaPssu := q 1 5,  loss := q 12 1 }),
  ("p1_pssu09_reject_zero_delta", { pStat := q 1 10, deltaPssu := q 0 1,    loss := q 100 1 }),
  ("p1_pssu10_reject_neg_delta",  { pStat := q 1 5,  deltaPssu := q (-1) 10, loss := q 50 1 }),
  ("p1_pssu11_reject_zero_loss",  { pStat := q 1 10, deltaPssu := q 1 2,    loss := q 0 1 }),
  ("p1_pssu12_reject_neg_loss",   { pStat := q 1 4,  deltaPssu := q 1 4,    loss := q (-20) 1 }),
  ("p1_pssu13_reject_both_zero",  { pStat := q 1 2,  deltaPssu := q 0 1,    loss := q 0 1 }),
  ("p1_pssu14_reject_both_neg",   { pStat := q 1 5,  deltaPssu := q (-1) 5, loss := q (-10) 1 }),
  ("p1_pssu15_reject_zero_d_hi",  { pStat := q 3 4,  deltaPssu := q 0 1,    loss := q 500 1 }),
  ("p1_pssu16_reject_neg_d_hi",   { pStat := q 4 5,  deltaPssu := q (-1) 20, loss := q 300 1 })
]

private def emitPssu : List String :=
  pssuCases.map fun (lbl, c) =>
    let exp := evalPssuDominates c
    let params := jObj [
      jField "p_stat" (jRat c.pStat),
      jField "delta_pssu" (jRat c.deltaPssu),
      jField "loss" (jRat c.loss)
    ]
    let metric := jObj [
      jField "static_loss" (jRat (RatQ.mul c.pStat c.loss)),
      jField "adaptive_loss" (jRat (RatQ.mul (RatQ.add c.pStat c.deltaPssu) c.loss))
    ]
    mkVectorJson lbl "p1_pssu" lbl exp params metric

/-! ## Family 3: P1 Fleet AF-7 Break-Even (`P17`, 8 accept + 8 reject) -/

private def fleetCases : List (String × FleetImmunizationConfig) := [
  ("p1_af7_01_accept", { nFleet := q 96 1, pEsc := q 1 10, lPatch := q 10 1, cGate := q 3 1 }),
  ("p1_af7_02_accept", { nFleet := q 50 1, pEsc := q 1 5,  lPatch := q 5 1,  cGate := q 10 1 }),
  ("p1_af7_03_accept", { nFleet := q 20 1, pEsc := q 1 4,  lPatch := q 8 1,  cGate := q 30 1 }),
  ("p1_af7_04_accept", { nFleet := q 12 1, pEsc := q 1 2,  lPatch := q 4 1,  cGate := q 20 1 }),
  ("p1_af7_05_accept", { nFleet := q 4 1,  pEsc := q 1 2,  lPatch := q 2 1,  cGate := q 3 1 }),
  ("p1_af7_06_accept", { nFleet := q 100 1, pEsc := q 1 20, lPatch := q 12 1, cGate := q 40 1 }),
  ("p1_af7_07_accept", { nFleet := q 15 1, pEsc := q 3 10, lPatch := q 10 1, cGate := q 44 1 }),
  ("p1_af7_08_accept", { nFleet := q 8 1,  pEsc := q 1 4,  lPatch := q 6 1,  cGate := q 11 1 }),
  ("p1_af7_09_reject_below_thresh", { nFleet := q 2 1,  pEsc := q 1 10, lPatch := q 10 1, cGate := q 3 1 }),
  ("p1_af7_10_reject_exact_tie",    { nFleet := q 3 1,  pEsc := q 1 10, lPatch := q 10 1, cGate := q 3 1 }),
  ("p1_af7_11_reject_zero_pesc",    { nFleet := q 96 1, pEsc := q 0 1,  lPatch := q 10 1, cGate := q 3 1 }),
  ("p1_af7_12_reject_zero_lpatch",  { nFleet := q 96 1, pEsc := q 1 10, lPatch := q 0 1,  cGate := q 3 1 }),
  ("p1_af7_13_reject_neg_pesc",     { nFleet := q 50 1, pEsc := q (-1) 10, lPatch := q 10 1, cGate := q (-100) 1 }),
  ("p1_af7_14_reject_neg_lpatch",   { nFleet := q 50 1, pEsc := q 1 10, lPatch := q (-5) 1, cGate := q (-50) 1 }),
  ("p1_af7_15_reject_zero_fleet",   { nFleet := q 0 1,  pEsc := q 1 2,  lPatch := q 10 1, cGate := q 1 1 }),
  ("p1_af7_16_reject_high_cgate",   { nFleet := q 10 1, pEsc := q 1 5,  lPatch := q 5 1,  cGate := q 25 1 })
]

private def emitFleet : List String :=
  fleetCases.map fun (lbl, f) =>
    let exp := evalFleetBreakeven f
    let params := jObj [
      jField "n_fleet" (jRat f.nFleet),
      jField "p_esc" (jRat f.pEsc),
      jField "l_patch" (jRat f.lPatch),
      jField "c_gate" (jRat f.cGate)
    ]
    let net := RatQ.sub (RatQ.mul f.nFleet (RatQ.mul f.pEsc f.lPatch)) f.cGate
    let metric := jObj [jField "net_savings" (jRat net)]
    mkVectorJson lbl "p1_fleet_af7" lbl exp params metric

/-! ## Family 4: P1 MTTI Exposure Integral Contraction (`P18`, 8 accept + 8 reject) -/

private def mttiCases : List (String × MttiConfig) := [
  ("p1_mtti01_accept", { lam := q 5 1,   mttiOld := q 10 1, mttiNew := q 2 1 }),
  ("p1_mtti02_accept", { lam := q 1 2,   mttiOld := q 8 1,  mttiNew := q 4 1 }),
  ("p1_mtti03_accept", { lam := q 3 4,   mttiOld := q 12 1, mttiNew := q 3 1 }),
  ("p1_mtti04_accept", { lam := q 10 1,  mttiOld := q 6 1,  mttiNew := q 1 1 }),
  ("p1_mtti05_accept", { lam := q 2 5,   mttiOld := q 5 1,  mttiNew := q 1 2 }),
  ("p1_mtti06_accept", { lam := q 7 1,   mttiOld := q 24 1, mttiNew := q 12 1 }),
  ("p1_mtti07_accept", { lam := q 1 10,  mttiOld := q 30 1, mttiNew := q 15 1 }),
  ("p1_mtti08_accept", { lam := q 4 1,   mttiOld := q 9 2,  mttiNew := q 3 2 }),
  ("p1_mtti09_reject_zero_lam",   { lam := q 0 1,    mttiOld := q 10 1, mttiNew := q 2 1 }),
  ("p1_mtti10_reject_neg_lam",    { lam := q (-2) 1, mttiOld := q 10 1, mttiNew := q 2 1 }),
  ("p1_mtti11_reject_equal_mtti", { lam := q 5 1,    mttiOld := q 6 1,  mttiNew := q 6 1 }),
  ("p1_mtti12_reject_worse_mtti", { lam := q 5 1,    mttiOld := q 4 1,  mttiNew := q 8 1 }),
  ("p1_mtti13_reject_zero_both",  { lam := q 3 1,    mttiOld := q 0 1,  mttiNew := q 0 1 }),
  ("p1_mtti14_reject_neg_lam_eq", { lam := q (-1) 2, mttiOld := q 5 1,  mttiNew := q 5 1 }),
  ("p1_mtti15_reject_slower_frac",{ lam := q 2 3,    mttiOld := q 3 2,  mttiNew := q 7 4 }),
  ("p1_mtti16_reject_zero_lam_hi",{ lam := q 0 1,    mttiOld := q 100 1, mttiNew := q 1 1 })
]

private def emitMtti : List String :=
  mttiCases.map fun (lbl, m) =>
    let exp := evalMttiContraction m
    let params := jObj [
      jField "lam" (jRat m.lam),
      jField "mtti_old" (jRat m.mttiOld),
      jField "mtti_new" (jRat m.mttiNew)
    ]
    let metric := jObj [
      jField "exposure_old" (jRat (RatQ.mul m.lam m.mttiOld)),
      jField "exposure_new" (jRat (RatQ.mul m.lam m.mttiNew))
    ]
    mkVectorJson lbl "p1_mtti" lbl exp params metric

/-! ## Family 5: P2 Multi-Step Ville e-Process Trajectory (`P9`, 8 accept + 8 reject) -/

private def villeCases : List (String × EProcessTrajectory) := [
  ("p2_v01_accept_3step",  { initWealth := q 1 1, factors := [q 5 2, q 2 1, q 4 1], alpha := q 1 20 }),
  ("p2_v02_accept_1step",  { initWealth := q 1 1, factors := [q 25 1], alpha := q 1 20 }),
  ("p2_v03_accept_exact",  { initWealth := q 1 1, factors := [q 2 1, q 5 1, q 2 1], alpha := q 1 20 }),
  ("p2_v04_accept_4step",  { initWealth := q 2 1, factors := [q 3 2, q 2 1, q 5 2, q 2 1], alpha := q 1 25 }),
  ("p2_v05_accept_alpha10",{ initWealth := q 1 1, factors := [q 3 1, q 4 1], alpha := q 1 10 }),
  ("p2_v06_accept_0step",  { initWealth := q 100 1, factors := [], alpha := q 1 50 }),
  ("p2_v07_accept_5step",  { initWealth := q 1 1, factors := [q 2 1, q 2 1, q 2 1, q 2 1, q 2 1], alpha := q 1 32 }),
  ("p2_v08_accept_mixed",  { initWealth := q 1 2, factors := [q 4 1, q 5 1, q 3 1], alpha := q 1 20 }),
  ("p2_v09_reject_below",      { initWealth := q 1 1, factors := [q 2 1, q 3 1], alpha := q 1 20 }),
  ("p2_v10_reject_zero_init",  { initWealth := q 0 1, factors := [q 10 1, q 10 1], alpha := q 1 20 }),
  ("p2_v11_reject_zero_fac",   { initWealth := q 1 1, factors := [q 10 1, q 0 1, q 5 1], alpha := q 1 20 }),
  ("p2_v12_reject_neg_fac",    { initWealth := q 1 1, factors := [q (-5) 1, q (-5) 1], alpha := q 1 20 }),
  ("p2_v13_reject_zero_alpha", { initWealth := q 1 1, factors := [q 20 1], alpha := q 0 1 }),
  ("p2_v14_reject_neg_alpha",  { initWealth := q 1 1, factors := [q 20 1], alpha := q (-1) 20 }),
  ("p2_v15_reject_shortfall",  { initWealth := q 1 1, factors := [q 3 2, q 3 2, q 3 2], alpha := q 1 5 }),
  ("p2_v16_reject_neg_init",   { initWealth := q (-1) 1, factors := [q 20 1], alpha := q (-1) 10 })
]

private def emitVille : List String :=
  villeCases.map fun (lbl, tr) =>
    let exp := evalVilleTrajectory tr
    let ev := eProcessValue tr
    let params := jObj [
      jField "init_wealth" (jRat tr.initWealth),
      jField "factors" (jRatList tr.factors),
      jField "alpha" (jRat tr.alpha)
    ]
    let metric := jObj [
      jField "e_value" (jRat ev),
      jField "e_times_alpha" (jRat (RatQ.mul ev tr.alpha))
    ]
    mkVectorJson lbl "p2_ville_trajectory" lbl exp params metric

/-! ## Family 6: P2 Two-Sided TNR Recovery PPV Lift (`P10`, 8 accept + 8 reject) -/

private def tnrCases : List (String × ConfusionProfile) := [
  ("p2_tnr01_accept", { pi := q 1 5,  tpr := q 9 10,  tnrBad := q 1 10, tnrGood := q 9 10 }),
  ("p2_tnr02_accept", { pi := q 1 10, tpr := q 4 5,   tnrBad := q 1 5,  tnrGood := q 4 5 }),
  ("p2_tnr03_accept", { pi := q 1 2,  tpr := q 1 1,   tnrBad := q 3 10, tnrGood := q 7 10 }),
  ("p2_tnr04_accept", { pi := q 1 20, tpr := q 95 100, tnrBad := q 0 1, tnrGood := q 9 10 }),
  ("p2_tnr05_accept", { pi := q 3 10, tpr := q 7 10,  tnrBad := q 1 4,  tnrGood := q 1 1 }),
  ("p2_tnr06_accept", { pi := q 2 5,  tpr := q 3 4,   tnrBad := q 2 5,  tnrGood := q 3 5 }),
  ("p2_tnr07_accept", { pi := q 1 4,  tpr := q 5 6,   tnrBad := q 1 6,  tnrGood := q 5 6 }),
  ("p2_tnr08_accept", { pi := q 9 10, tpr := q 1 2,   tnrBad := q 3 10, tnrGood := q 8 10 }),
  ("p2_tnr09_reject_tnr_zero",   { pi := q 1 5,  tpr := q 1 1,  tnrBad := q 0 1,  tnrGood := q 0 1 }),
  ("p2_tnr10_reject_tnr_equal",  { pi := q 1 5,  tpr := q 9 10, tnrBad := q 1 2,  tnrGood := q 1 2 }),
  ("p2_tnr11_reject_tnr_drop",   { pi := q 1 5,  tpr := q 9 10, tnrBad := q 4 5,  tnrGood := q 2 5 }),
  ("p2_tnr12_reject_pi_zero",    { pi := q 0 1,  tpr := q 9 10, tnrBad := q 1 10, tnrGood := q 9 10 }),
  ("p2_tnr13_reject_pi_one",     { pi := q 1 1,  tpr := q 9 10, tnrBad := q 1 10, tnrGood := q 9 10 }),
  ("p2_tnr14_reject_tpr_zero",   { pi := q 1 5,  tpr := q 0 1,  tnrBad := q 1 10, tnrGood := q 9 10 }),
  ("p2_tnr15_reject_tnr_gt_one", { pi := q 1 5,  tpr := q 9 10, tnrBad := q 1 2,  tnrGood := q 11 10 }),
  ("p2_tnr16_reject_neg_tnr",    { pi := q 1 4,  tpr := q 4 5,  tnrBad := q (-1) 5, tnrGood := q 0 1 })
]

private def emitTnr : List String :=
  tnrCases.map fun (lbl, cp) =>
    let exp := evalTwoSidedTnrLift cp
    let params := jObj [
      jField "pi" (jRat cp.pi),
      jField "tpr" (jRat cp.tpr),
      jField "tnr_bad" (jRat cp.tnrBad),
      jField "tnr_good" (jRat cp.tnrGood)
    ]
    let metric := jObj [
      jField "ppv_den_bad" (jRat (ppvDen cp.pi cp.tpr cp.tnrBad)),
      jField "ppv_den_good" (jRat (ppvDen cp.pi cp.tpr cp.tnrGood))
    ]
    mkVectorJson lbl "p2_tnr_ppv_lift" lbl exp params metric

/-! ## Family 7: P2 Exact-Oracle Purity (`P16`, 8 accept + 8 reject) -/

private def oracleCases : List (String × OraclePurityConfig) := [
  ("p2_or01_accept", { eps := q 1 10,  cErr := q 20 1, gain := q 10 1 }),
  ("p2_or02_accept", { eps := q 1 20,  cErr := q 5 1,  gain := q 5 1 }),
  ("p2_or03_accept", { eps := q 1 100, cErr := q 10 1, gain := q 1 1 }),
  ("p2_or04_accept", { eps := q 1 4,   cErr := q 0 1,  gain := q 8 1 }),
  ("p2_or05_accept", { eps := q 1 5,   cErr := q 12 1, gain := q 0 1 }),
  ("p2_or06_accept", { eps := q 1 2,   cErr := q 15 1, gain := q 3 1 }),
  ("p2_or07_accept", { eps := q 3 10,  cErr := q 4 1,  gain := q 6 1 }),
  ("p2_or08_accept", { eps := q 1 50,  cErr := q 100 1, gain := q 25 1 }),
  ("p2_or09_reject_zero_eps",  { eps := q 0 1,     cErr := q 20 1,  gain := q 10 1 }),
  ("p2_or10_reject_neg_eps",   { eps := q (-1) 10, cErr := q 20 1,  gain := q 10 1 }),
  ("p2_or11_reject_zero_sum",  { eps := q 1 10,    cErr := q 0 1,   gain := q 0 1 }),
  ("p2_or12_reject_neg_sum",   { eps := q 1 10,    cErr := q (-10) 1, gain := q 5 1 }),
  ("p2_or13_reject_both_neg",  { eps := q 1 5,     cErr := q (-4) 1, gain := q (-2) 1 }),
  ("p2_or14_reject_cancel_sum",{ eps := q 1 4,     cErr := q (-7) 1, gain := q 7 1 }),
  ("p2_or15_reject_zero_eps2", { eps := q 0 1,     cErr := q 1 1,   gain := q 99 1 }),
  ("p2_or16_reject_neg_eps2",  { eps := q (-1) 50, cErr := q 50 1,  gain := q 50 1 })
]

private def emitOracle : List String :=
  oracleCases.map fun (lbl, cfg) =>
    let exp := evalOraclePurity cfg
    let params := jObj [
      jField "eps" (jRat cfg.eps),
      jField "c_err" (jRat cfg.cErr),
      jField "gain" (jRat cfg.gain)
    ]
    let metric := jObj [
      jField "contaminated_value" (jRat (contaminatedValue cfg)),
      jField "pure_gain" (jRat cfg.gain)
    ]
    mkVectorJson lbl "p2_oracle_purity" lbl exp params metric

/-! ## Family 8: P3 24-Threat CTCM-v2 Galois Coverage (`P3`/`P11`, 8 accept + 8 reject) -/

private def galoisCases : List (String × Nat × Nat) := [
  ("p3_g01_accept_full_all",     0xFFFFFF, 0xFFFFFF),
  ("p3_g02_accept_cross_link04", 0x000001, 0x000011),
  ("p3_g03_accept_cross_link89", 0x000100, 0x000300),
  ("p3_g04_accept_s1_s2",        0x0000FF, 0x0000FF),
  ("p3_g05_accept_s1_s3_link",   0x00010F, 0x00031F),
  ("p3_g06_accept_empty_req",    0x000000, 0x000000),
  ("p3_g07_accept_upper_half",   0xFFF000, 0x0FF000),
  ("p3_g08_accept_full_drop4_9", 0xFFFDFF, 0xFFFFFF),
  ("p3_g09_reject_single_for_all",  0x000001, 0xFFFFFF),
  ("p3_g10_reject_empty_controls",  0x000000, 0x000001),
  ("p3_g11_reject_missing_bit16",   0x00FFFF, 0x010000),
  ("p3_g12_reject_missing_bit23",   0x7FFFFF, 0xFFFFFF),
  ("p3_g13_reject_non_monotone",    0x000001, 0x000003),
  ("p3_g14_reject_s1_vs_s4",        0x00000F, 0x00F000),
  ("p3_g15_reject_odd_vs_even",     0x555555, 0xAAAAAA),
  ("p3_g16_reject_missing_s6",      0x0FFFFF, 0xFFFFFF)
]

private def emitGalois : List String :=
  galoisCases.map fun (lbl, cMask, rMask) =>
    let ctrls := natMaskToFin24 cMask
    let req := natMaskToFin24 rMask
    let cov := galoisAlpha24 ctcmV2Rel ctrls
    let exp := evalGaloisClosureAdmit ctcmV2Rel ctrls req
    let res := residualSurface24 (fun _ => 1) cov
    let params := jObj [
      jField "controls_mask" (jNat cMask),
      jField "required_mask" (jNat rMask)
    ]
    let metric := jObj [
      jField "residual_threats" (jInt res),
      jField "covered_threats" (jInt (coveredSurface24 (fun _ => 1) cov))
    ]
    mkVectorJson lbl "p3_galois_ctcm24" lbl exp params metric

/-! ## Family 9: P4 Immune Equilibrium (`P12`, 8 accept + 8 reject) -/

private def immuneCases : List (String × ImmuneProfile) := [
  ("p4_im01_accept", { fprHi := q 1 10, fprLo := q 1 100, leakHi := q 1 20, leakLo := q 1 50,  cFp := q 40 1, cFn := q 100 1, fprCap := q 1 50 }),
  ("p4_im02_accept", { fprHi := q 1 5,  fprLo := q 1 50,  leakHi := q 1 10, leakLo := q 1 10,  cFp := q 20 1, cFn := q 50 1,  fprCap := q 1 50 }),
  ("p4_im03_accept", { fprHi := q 3 20, fprLo := q 1 200, leakHi := q 1 25, leakLo := q 1 100, cFp := q 60 1, cFn := q 0 1,   fprCap := q 1 50 }),
  ("p4_im04_accept", { fprHi := q 1 20, fprLo := q 0 1,   leakHi := q 1 10, leakLo := q 1 20,  cFp := q 10 1, cFn := q 25 1,  fprCap := q 1 50 }),
  ("p4_im05_accept", { fprHi := q 1 4,  fprLo := q 3 200, leakHi := q 1 5,  leakLo := q 1 10,  cFp := q 30 1, cFn := q 80 1,  fprCap := q 1 50 }),
  ("p4_im06_accept", { fprHi := q 1 2,  fprLo := q 1 100, leakHi := q 1 4,  leakLo := q 1 4,   cFp := q 15 1, cFn := q 10 1,  fprCap := q 1 50 }),
  ("p4_im07_accept", { fprHi := q 1 25, fprLo := q 1 100, leakHi := q 3 50, leakLo := q 1 50,  cFp := q 50 1, cFn := q 200 1, fprCap := q 1 50 }),
  ("p4_im08_accept", { fprHi := q 2 25, fprLo := q 1 50,  leakHi := q 1 8,  leakLo := q 1 16,  cFp := q 12 1, cFn := q 64 1,  fprCap := q 1 50 }),
  ("p4_im09_reject_cap_breach",  { fprHi := q 1 2,  fprLo := q 1 5,   leakHi := q 1 10, leakLo := q 1 20, cFp := q 40 1, cFn := q 100 1, fprCap := q 1 50 }),
  ("p4_im10_reject_equal_fpr",   { fprHi := q 1 50, fprLo := q 1 50,  leakHi := q 1 10, leakLo := q 1 20, cFp := q 40 1, cFn := q 100 1, fprCap := q 1 50 }),
  ("p4_im11_reject_higher_fpr",  { fprHi := q 1 100, fprLo := q 1 50, leakHi := q 1 10, leakLo := q 1 20, cFp := q 40 1, cFn := q 100 1, fprCap := q 1 50 }),
  ("p4_im12_reject_higher_leak", { fprHi := q 1 10, fprLo := q 1 100, leakHi := q 1 50, leakLo := q 1 20, cFp := q 40 1, cFn := q 100 1, fprCap := q 1 50 }),
  ("p4_im13_reject_zero_cfp",    { fprHi := q 1 10, fprLo := q 1 100, leakHi := q 1 20, leakLo := q 1 50, cFp := q 0 1,  cFn := q 100 1, fprCap := q 1 50 }),
  ("p4_im14_reject_neg_cfp",     { fprHi := q 1 10, fprLo := q 1 100, leakHi := q 1 20, leakLo := q 1 50, cFp := q (-5) 1, cFn := q 100 1, fprCap := q 1 50 }),
  ("p4_im15_reject_neg_cfn",     { fprHi := q 1 10, fprLo := q 1 100, leakHi := q 1 20, leakLo := q 1 50, cFp := q 40 1, cFn := q (-10) 1, fprCap := q 1 50 }),
  ("p4_im16_reject_slight_cap",  { fprHi := q 1 10, fprLo := q 21 1000, leakHi := q 1 20, leakLo := q 1 50, cFp := q 40 1, cFn := q 100 1, fprCap := q 1 50 })
]

private def emitImmune : List String :=
  immuneCases.map fun (lbl, ip) =>
    let exp := evalImmuneCalibration ip
    let params := jObj [
      jField "fpr_hi" (jRat ip.fprHi),
      jField "fpr_lo" (jRat ip.fprLo),
      jField "leak_hi" (jRat ip.leakHi),
      jField "leak_lo" (jRat ip.leakLo),
      jField "c_fp" (jRat ip.cFp),
      jField "c_fn" (jRat ip.cFn),
      jField "fpr_cap" (jRat ip.fprCap)
    ]
    let metric := jObj [
      jField "cost_lo" (jRat (immuneTotalCost ip.fprLo ip.leakLo ip.cFp ip.cFn)),
      jField "cost_hi" (jRat (immuneTotalCost ip.fprHi ip.leakHi ip.cFp ip.cFn))
    ]
    mkVectorJson lbl "p4_immune_calibration" lbl exp params metric

/-! ## Family 10: P5 OWASP Multi-Layer Tool Gateway (`P15`, 8 accept + 8 reject) -/

private def owaspCases : List (String × OwaspGatewayStack) := [
  ("p5_ow01_accept_4layer",   { pLlm := q 3 5,  layers := [q 1 2, q 1 5, q 1 4, q 1 2] }),
  ("p5_ow02_accept_1layer",   { pLlm := q 4 5,  layers := [q 1 10] }),
  ("p5_ow03_accept_2layer",   { pLlm := q 1 2,  layers := [q 1 1, q 1 4] }),
  ("p5_ow04_accept_3layer",   { pLlm := q 9 10, layers := [q 1 2, q 1 3, q 1 5] }),
  ("p5_ow05_accept_5layer",   { pLlm := q 7 10, layers := [q 4 5, q 1 2, q 1 2, q 1 2, q 1 2] }),
  ("p5_ow06_accept_zero_gate",{ pLlm := q 1 1,  layers := [q 1 2, q 0 1, q 1 2, q 1 2] }),
  ("p5_ow07_accept_4l_tight", { pLlm := q 19 20, layers := [q 1 1, q 9 10, q 1 1, q 1 1] }),
  ("p5_ow08_accept_6layer",   { pLlm := q 2 3,  layers := [q 1 2, q 1 2, q 1 2, q 1 2, q 1 2, q 1 2] }),
  ("p5_ow09_reject_all_ones",   { pLlm := q 3 5,   layers := [q 1 1, q 1 1, q 1 1, q 1 1] }),
  ("p5_ow10_reject_empty",      { pLlm := q 3 5,   layers := [] }),
  ("p5_ow11_reject_zero_pllm",  { pLlm := q 0 1,   layers := [q 1 2, q 1 5, q 1 4, q 1 2] }),
  ("p5_ow12_reject_neg_pllm",   { pLlm := q (-1) 5, layers := [q 1 2, q 1 5] }),
  ("p5_ow13_reject_layer_gt1",  { pLlm := q 3 5,   layers := [q 1 2, q 6 5, q 1 4] }),
  ("p5_ow14_reject_layer_neg",  { pLlm := q 3 5,   layers := [q 1 2, q (-1) 5, q 1 4] }),
  ("p5_ow15_reject_single_one", { pLlm := q 4 5,   layers := [q 1 1] }),
  ("p5_ow16_reject_2l_ones",    { pLlm := q 1 2,   layers := [q 1 1, q 1 1] })
]

private def emitOwasp : List String :=
  owaspCases.map fun (lbl, st) =>
    let exp := evalOwaspGatewayStack st
    let params := jObj [
      jField "p_llm" (jRat st.pLlm),
      jField "layers" (jRatList st.layers)
    ]
    let metric := jObj [
      jField "composite_bypass" (jRat (compositeBypass st)),
      jField "layer_count" (jNat st.layers.length)
    ]
    mkVectorJson lbl "p5_owasp_gateway" lbl exp params metric

private def allVectors : List String :=
  emitStackelberg ++ emitPssu ++ emitFleet ++ emitMtti ++
  emitVille ++ emitTnr ++ emitOracle ++ emitGalois ++
  emitImmune ++ emitOwasp

private def renderDoc : String :=
  let rows := allVectors
  let body := String.intercalate ",\n    " rows
  "{\n" ++
  "  \"schema_version\": \"purplecontrolcert.golden_vectors.v1\",\n" ++
  "  \"generator\": \"lean/EmitGoldenVectors.lean\",\n" ++
  "  \"constellation_core_version\": \"2.0.0\",\n" ++
  "  \"total_vectors\": " ++ toString rows.length ++ ",\n" ++
  "  \"accept_vectors\": 80,\n" ++
  "  \"reject_vectors\": 80,\n" ++
  "  \"families\": 10,\n" ++
  "  \"vectors\": [\n    " ++ body ++ "\n  ]\n" ++
  "}\n"

def main (args : List String) : IO Unit := do
  let doc := renderDoc
  if args.contains "--stdout" then
    IO.print doc
  else
    let outPath : System.FilePath := "../artifacts/golden_vectors.json"
    IO.FS.writeFile outPath doc
    IO.println s!"Wrote {allVectors.length} golden vectors to {outPath}"
