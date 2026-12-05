# WS-E-2 — #SAT counting instances from quantum circuits: STATUS (no results yet)

**Status: interrupted, setup stage only.** The agent hit an account usage limit (resets 2026-12-05 12:21:45)
after building and partly validating its tooling, before producing any scaling data. This note was written by the
main session from the saved logs. No numbers below bear on the success/kill criteria.

## What exists (`code/`, validated per `logs/`)
- `circuits.py` — QFT / inverse-QFT Clifford+T synthesis, Toffoli-level VBE modular exponentiation (source text
  `data/vbe95.txt`), random Clifford+T, Toffoli-in-7-T (`toffoli_7t.py`).
- `cliffordt.py` — exact ZW/state-vector simulation.
- `encode.py` — two CNF encodings of an amplitude term as a #SAT instance (`encode_lean`, `encode_paper`),
  `direct_path_counts` (direct enumeration) and `amplitude_from_counts` (the eight-term combination).
- `logs/verify_circuits.log`, `logs/test_circuits.log`: QFT synthesis verified against the exact DFT operator for
  n = 2…8 (actual error ≤ error bound; e.g. n = 8: G = 5417, bound 2.37e-2, actual 9.49e-3). For n ≥ 9 the exact
  DFT check was skipped (NaN).
- `logs/test_encode.log` — encoder validation against brute-force counts and exact state-vector amplitudes on tiny
  random circuits (this run was still executing when the agent stopped).

## Known defects at interruption
- The Toffoli-level modular-exponentiation generator fails its exhaustive classical check for the Shor instances
  (N = 9 a = 2 and N = 15 a = 7: `classical-check=FAIL (44 inputs)`; controlled_mult for n = 3, N = 5 passes).
  Until fixed, no "circuit family containing Shor's algorithm" data can be produced.
- `test_circuits.log` ends in a traceback (`simulate_classical` unpacking error) — a harness bug after the IQFT lines.

## What is missing
- Variable counts, clause-graph degree, treewidth bounds and counting time for n = 10…40 for any family.
- The exponent fits and the verdict against the success/kill criteria.

## Plan on relaunch
1. Fix the modexp generator (make the exhaustive classical check pass for all instances).
2. Finish encoder validation on random Clifford+T circuits (brute-force counts == direct path counts == exact
   state-vector amplitudes).
3. Build instances for random Clifford+T, QFT and Shor-type families; record v, clauses, min-fill/min-degree
   treewidth upper bounds, and exact counting time with timeouts; fit exponents; report.

## Addendum (2026-12-05T04:08:38Z)

The encoder validation test that was still running at the interruption ended on its own size guard:
`AssertionError: 28` in `brute_count` (an instance with 28 variables exceeded the test limit of 22).
That is a limit of the test harness, not a detected encoder mismatch; the validation never ran to completion.
No scaling data exists. Third-party source files (`data/`) and the virtual environment are not redistributed.
