# WS-E-3 — Structure of the bad inputs of the AA/Turturean heuristic simulator

**Status: RECONSTRUCTED REPORT.** The agent running this experiment was interrupted by an account usage limit
before writing its report. This document was written by the main session from the agent's saved logs
(`logs/*.log`), results (`results/*.json`, `*.npz`), sources (`SOURCES.md`) and code (`e3core.py`, `run_e3.py`,
`mk_tables.py`). Numbers below are quoted verbatim from the logs. Interpretations are marked **[inferred]** where
they rest on reading the code/logs rather than on the agent's own conclusions. Re-run before citing.

## STEP 0 — Well-posedness (resolved: the experiment is well-posed, with a caveat)

The brief asked whether an *explicit* heuristic simulator exists. It does. Turturean's proof
(arXiv:2611.09773, Thm 1.1 / Cor. 1.2, quoted in `SOURCES.md` [S1]) and Aaronson–Ambainis 2014 (Thm 3.3, [S2])
give a concrete algorithm: while the variance of the acceptance polynomial with the queried bits fixed exceeds
ε²δ/2, query a variable of influence ≥ (ε²δ/(4T))^7; otherwise stop and output the mean. It stops within
(4T)^8 ε^{-14} δ^{-8} queries except with probability δ/2 — **query**-efficient; its *time* efficiency is exactly
route E's open gap (finding the influential variable is the hard step). The agent implemented this simulator and
validated every acceptance probability against explicit state-vector simulation (cross-check errors ≤ 2e-15,
`logs/validate.log`). Influence values were cross-checked against brute force on random trees (max rel. err 8.5e-16).

**Caveat (the promise problem issue).** Aaronson–Ambainis's own remark on Simon ([S2]): the algorithm "always
output 0" is correct on almost all inputs of a promise problem. The experiment confirms this numerically (§2.1).

## 1. Problems studied

| Family | Total? | Notes |
|---|---|---|
| Recursive Fourier Sampling (Bernstein–Vazirani), N = 16 oracle bits | as an oracle decision problem, yes; **with promises** | promised inputs 28 / 65536 |
| Forrelation (Aaronson–Ambainis), n = 1…12 | gap problem (promise) | closed form cross-checked with circuit |
| Grover-style search, 16 bits, K = 3, depth 3 | total (fixed marked pattern) | exact DP + 65536 exhaustive |
| Random T = 1 and T = 2 query algorithms, N = 8 and N = 16 | total | acceptance probabilities from explicit circuits |

## 2. Findings (verbatim numbers from `logs/`)

### 2.1 Promise problems: the average-case guarantee is vacuous
`logs/rfs.log`: **promised inputs = 28 / 65536 = 0.000427** (brute-force recount agrees). The simulator's bad set
`|B|` is 0 or (at loose parameters, eps ≥ 0.3, delta 0.5) 1024 inputs of which exactly **1 is promised** and 1023
non-promised. "err vs total completion" ≈ 53,269–65,509 — i.e. the heuristic disagrees with the *total completion*
on nearly everything, while being "correct on most inputs" because almost all inputs are off-promise.
**[inferred]** This is the numerical form of barriers-writeup §6.1(iii): AA's guarantee says nothing about the
inputs on which a quantum algorithm's promise problem lives.

`logs/forrelation_sampling.log` (random inputs): std(Φ)·2^{n/2} ≈ 1 for n = 4…12; P(|Φ| > 0.1) falls
0.763 (n=4) → 0.252 (n=7) → 0.0014 (n=10) → 0 (n=12). **[inferred]** Forrelation is concentrated near 0 on random
inputs, so "output 0" is a near-perfect heuristic — and useless for the gapped problem.

### 2.2 Grover-16: the bad inputs are the extreme ones
`logs/grover16.log`: at eps 0.1/delta 0.1, depth 16, 22,413 leaves, `|B| = 0`. At looser settings the tree stops at
the root and `|B|` = 1 (bad weight [0]) or 2 (bad weights [0, 16]) of 65,536. **[inferred]** The only inputs the
root-mean heuristic gets wrong are the all-zeros and all-ones strings.

### 2.3 Random total algorithms (N = 16): structured, but not cheaply predictable
`logs/random.log`, random T = 1 algorithm (var 0.0119, 16 inputs, 65,536 points), two analysis settings:

| quantity | eps 0.2, delta 0.298 | eps 0.2, delta 0.477 |
|---|---|---|
| \|B\| (density) | 40 (0.00061) | 1172 (0.0179) |
| bad inputs found in leaves | 26 | 184 |
| xor-stab | 2 | 2 |
| transpositions / random perms preserving B | 0 / 0 of 2000 | 0 / 0 |
| oracle AUC | 0.914 | 0.934 |
| p-range of bad inputs | [0.216, 0.762] | [0.139, 0.861] |
| low-degree Fourier mass ratios (levels 0..3) vs baseline | [0, 3.72, 0, 3.02] | [0, 27.46, 0, 8.76] |
| best single-bit predictor: FN at zero-flag | 0.5 | 0.5 |
| weight-cell predictor: FN at flag ≤ 0.1 / ≤ 0.5 / ≤ 1.0 | 0.9 / 0.55 / 0.0 | — / 0.52 / 0.0 |
| leaf-id predictor: FN at flag ≤ 0.18 / ≤ 0.5 / ≤ 1.0 | — / — / 0.0 | 0.61 / 0.17 / 0.0 |
| q = 3 coordinate cover: min flag rate for zero FN | 0.75 | 1.0 |
| bad-input Hamming-weight profile | unimodal, peak at weight 8 (8 of 40) | binomial-shaped, peak 228 at weight 8 |

**[inferred]** Reading: the bad set is *not* invariant under XOR relabelings or permutations (xor-stab = 2 means only
identity and complement preserve it; 0 of 2000 random permutations do) — so it is structured relative to the
algorithm's influence pattern, not a random subset *as a set*. Its Hamming-weight profile, however, is
binomial-shaped — what a uniformly random subset of the same density would show — so weight does not separate it.
Among the cheap statistics tested (single bit, Hamming-weight cell, low-degree Fourier mass, small coordinate
covers), none achieves low false-negative rate without flagging 50–100% of inputs. The one strong predictor
(AUC 0.91–0.93) is labelled "oracle" **[inferred: it uses the exact acceptance probability p(x), which is the
BQP-hard quantity]** — consistent with WS-D's observation that influence/probability estimation is itself the hard
step. `logs/small.log` (N = 8) shows the same pattern at smaller scale: xor-stab = 2, permutation-stability mostly
1–4 of 8! (i.e. essentially none), low-degree mass at levels 1–2 (the algorithm's polynomial degree).

## 3. Verdict against the brief's criteria

- **Success criterion** (a poly-time statistic predicting bad inputs with FN ≤ 1/poly(n)): **not met** by any
  cheap statistic tested; met only by the oracle statistic that already knows p(x).
- **Kill criterion** ("bad inputs indistinguishable from uniform under every relabeling and no poly-time statistic
  separates them"): **partially met, with a precise refinement.** As *sets*, the bad inputs are distinguishable
  from uniform (they are not relabeling-invariant). As far as the tested *poly-time statistics* go, they are not
  separable at low false-negative rate. The obstruction is exactly the time gap: knowing *where* the heuristic fails
  seems to require the very probability information a classical simulator lacks.

**Conclusion [inferred].** The local-repair route to upgrading the AA simulator from average case to worst case has
no cheap predictor in these experiments; the predictor that works needs quantum-equivalent information. For promise
problems the average-case guarantee is vacuous (promised density ~4e-4 for RFS at N = 16). This is evidence — at
N ≤ 16, on four families — that route E's worst-case gap is real and not bridgeable by local statistics.

## 4. Caveats
- Reconstructed, not agent-authored; field semantics (v0, rootvar, xor-stab, "oracle AUC", FN tables) are inferred
  from the logs and `run_e3.py` names. Small N (≤ 16 bits). Random algorithms are T ≤ 2 queries.
- Permutation-invariance was tested with 2000 random permutations, not exhaustively (except where "exact" is logged).
- The companion experiment WS-E-1 (is influence estimation BQP-hard?) remains the formal question that would turn
  the "oracle predictor" observation into a theorem.

## 5. Artifacts
`e3core.py` (simulator, exact/dynamic programming, analysis), `run_e3.py` (driver), `mk_tables.py`, `show.py`,
`results/` (JSON + `.npz` tables), `logs/` (validate, small, rfs, grover16, forrelation_sampling, random),
`SOURCES.md` (primary sources with line references).
