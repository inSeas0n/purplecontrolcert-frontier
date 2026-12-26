# Security Policy

## Scope & Defensive-Only Verification Posture

`PurpleControlCert` is a defensive-only formal verification and cross-language exact-rational parity repository certifying quantitative adaptive adversarial defense, anytime-valid oracle calibration, 24-threat `CTCM-v2` Galois lattice coverage, biological autoimmune-FPR equilibrium, and AI Control / RSI sabotage decorrelation laws (`P5`–`P18`) in Pure-`Init` Lean `4.37.0` paired with a zero-dependency Python exact-rational reference engine.

- **Defensive-only mutant witnesses (`BugInjection/Mutants/M01..M05`):** All five mutant patches and Lean disproofs operate strictly on local Python/Lean models inside isolated `TemporaryDirectory()` sandboxes (`live_repo_unchanged == true`, zero exploit or DoS payloads).
- **Read-only snapshot Channel-1 Connectome audit:** `python/channel1_purple_audit.py` records pre/post SHA-256 hashes of `%LOCALAPPDATA%\connectome\stream_confusion.json`, `aaeli_state.sqlite`, and `failure_memory.sqlite`, copies `.sqlite`/`-wal`/`-shm` into a disposable `TemporaryDirectory()`, opens SQLite strictly via `file:...?mode=ro&immutable=1`, asserts exact pre/post hash equality (`0` host mutations, `0 B` GPU), redacts all host paths, and supports offline `--ci-fixture`.
- **Zero external network calls:** All Lean builds, golden-vector parity checks, mutant reintroductions, and verification scripts execute deterministically offline (`0` network mutations, `0` remotes, `0` pushes).

## Reporting a Security or Soundness Issue

For soundness bugs, TCB scanner gaps, or reproducibility defects in `PurpleControlCert` verification artifacts, please contact **Jordan D. Endres** (`jdendres93@gmail.com`).
