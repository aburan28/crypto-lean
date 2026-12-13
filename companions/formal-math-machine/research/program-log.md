# P vs BQP — Honest Research Program

*(Copy of the canonical program log as of 2026-12-05 UTC. Paths such as `pr/`, `exp/`, `verify/` below refer to the
session's working directory `/Volumes/SSD990/llm/tmp/opencode/p-vs-bqp/`; the reports and experiments are reproduced
under `research/` here, fetched third-party sources under `src/` are not.)*

**Goal (user-set):** prove `Machine.BQP ⊆ Machine.P` (equivalently `P = BQP`, since `P ⊆ BQP` is proven).
**Status of the goal:** open problem since Bernstein–Vazirani 1993; no proof known as of Dec 4, 2026.
This program pursues every legitimate avenue. Success is **not** guaranteed and will **not** be claimed
without machine-checkable evidence.

## Non-negotiable rules

1. No fabricated proofs. No `sorryAx` in anything claimed proven. Every Lean claim passes
   `lake build Challenge.Machine` and `#print axioms` listing only `[propext, Classical.choice, Quot.sound]`.
2. Every literature claim cites a fetched source; anything unverified is marked "unverified".
3. Negative results are results: they are logged, not hidden.
4. Repo edits are confined to `lattices/Challenge/Machine.lean` (Conductor conflict check: `allow`).
   No imports from `proof/` into the Challenge sheet (that would name-clash and defeat the challenge).
5. The main goal is never marked complete unless `Machine.BQP ⊆ Machine.P` is literally proven in Lean
   with a clean axiom audit — which would be a discovery of the century, and is treated as such.

## Machine-checked so far (Dec 4, 2026, `lattices/Challenge/Machine.lean`)

| Theorem | Statement | Axioms |
|---|---|---|
| `P_subset_BPP` | P ⊆ BPP | standard 3, clean |
| `BPP_subset_BQP` | BPP ⊆ BQP | standard 3, clean |
| `p_subset_bqp` (audit file) | P ⊆ BQP via `.trans` | standard 3, clean |
| `PolyTime.onAllAnswers_subset_onTrueAnswers` | oracle-answer forms | standard 3, clean |
| `PolySpace.onAllAnswers_subset_onTrueAnswers` | oracle-answer forms (space) | standard 3, clean |
| `polyTime_subset_polySpace` | PolyTime k p ⊆ PolySpace k p, for ANY model k (classical or quantum) | standard 3, clean |
| `P_subset_PSPACE` | P ⊆ PSPACE | standard 3, clean |
| `Crypto.Prog.space_le_cost` | on every branch of a run, space ≤ cost | standard 3, clean |
| `callCost_le_cost` | cost covers every oracle call (classical or coherent) at its own price | standard 3, clean |
| `qubitsWithin_space` | a bound on space is a bound on qubits | standard 3, clean |
| `uses_time_for_all` | a bound on time bounds qubits, space and queries | standard 3, clean |
| `exists_spelled` | every string shorter than the query width can be asked (witness: the string, then a 1, then zeros) | standard 3, clean |
| `gate_mem_unitaryGroup` | a gate on distinct qubits is unitary on the bank (via: every gate matrix unitary; `onQubits` preserves unitarity for injective placements — fiber reindexing over `pick q`) | standard 3, clean |
| `QCirc.sum_outProb` | the output probabilities of a circuit sum to 1 (operator = product of unitaries; a unitary's column has norm 1; outputs partition basis states by `setWidth`) | standard 3, clean |

Audit script: `/Volumes/SSD990/llm/tmp/opencode/check_bqp_chain.lean`.

## Workstreams

| ID | Workstream | Status | Output |
|---|---|---|---|
| WS-A | Lean port of "time bounds space" → `P ⊆ PSPACE` (`polyTime_subset_polySpace`, `P_subset_PSPACE`) | **complete** (+ bonus `space_le_cost`) | 42 private helper lemmas, +524 lines, all axiom-clean |
| WS-B | Audit of publicly claimed proofs of `BQP ⊆ P` | **complete** | `audit-claimed-proofs.md` (492 lines, 12 sections) |
| WS-C | Meta-mathematical barriers write-up (relativization, algebrization, natural proofs, AA 2026) | **complete** | `barriers-writeup.md` (~5,100 words, 44 refs, verification appendix) |
| WS-D | Map of attack routes toward `BQP ⊆ P` and their known obstructions | **complete** | `attack-routes.md` (~5,600 words; all routes obstructed-but-open or excluded) |
| WS-E-1 | Route E time gap: is influence estimation BQP-hard? (Lean) | deferred — needs amplitude-estimation/amplification machinery absent from the Challenge context (several-thousand-line library); revisit as a separate Lean project after WS-A | — |
| WS-E-2 | Route A1 ladder: #SAT instances from Clifford+T/QFT/Shor circuits — variable count, treewidth, solver time scaling (computational) | **interrupted by usage limit at setup stage**; generators built, QFT synthesis verified vs exact DFT (n ≤ 8); Shor-type modexp generator fails its classical check; encoder validation was mid-run; **no scaling data** | `exp/e2/STATUS.md` (results pending relaunch) |
| WS-E-3 | Route E worst-case gap: structure of bad inputs for heuristic simulators (computational; well-posedness to be assessed first) | **report reconstructed** from the interrupted agent's logs (`exp/e3/REPORT.md`) | verdict: no cheap predictor of bad inputs (only the "oracle" statistic that knows p(x), AUC 0.91–0.93); bad sets not relabeling-invariant but binomial in weight; promise problems: promised density 4.3e-4 (RFS, N=16) so the AA guarantee is vacuous there |
| WS-V | Independent verification that the repo's reference proofs (`Solution.Machine` → `BQP_eq`, `P_eq`, `machine_eq_standard`) compile and are axiom-clean — establishes the Challenge statement of `BQP ⊆ P` is faithful | **complete**: `lake build Solution.Machine` succeeded (2820 jobs; one transient EINTR failure resumed cleanly); **all 63 compared theorems** depend only on `[propext, Classical.choice, Quot.sound]`, 0 `sorryAx` | `audit_solution.out` (in `/Volumes/SSD990/llm/tmp/opencode/`) |
| WS-A2 | Machine-meter theorems on top of WS-A's helpers: `callCost_le_cost`, `qubitsWithin_space`, `uses_time_for_all` | **complete** (+456 lines, 23 helpers, all axiom-clean) | edits in `Challenge/Machine.lean` + report |
| WS-A3 | Next semantic inductions reusing the helpers: `qubitsWithin_zero_of_classical`, `depth_eq_zero_of_classical`, `depth_le_cost_mul`, `exists_spelled` | **interrupted by account usage limit** (resets 2026-12-05 12:21:45) before any edit; `exists_spelled` then proven directly in the main session (verified). Remaining three to relaunch after the reset or attempt directly | edits in `Challenge/Machine.lean` + report |

Queued follow-ups for WS-A, with measured scope:
- `polyTime_eq_two_thirds` / `solvedBy_amplified` (error amplification): reference proofs import
  `CryptoConsistency.BoundedError.{BQP,Clock,Vote}` and `Coins.{Draw,Tape}` — 758 lines in those two
  directories, plus a wide transitive base (`Crypto.Probability.{Bits,Majority}`, `Crypto.Lang.Program.*`,
  `Crypto.Spec.Solves`, `Crypto.World.Tape`, ...). Estimated port: several thousand lines of library.
  Verdict: large; decide after WS-A lands.
- `BQP ⊆ PSPACE` in the machine model (Bernstein–Vazirani poly-space simulation): additionally needs the
  quantum `Uses → space` step and a classical poly-space simulation of quantum runs. Largest item; defer.

## Decision log

- **2026-12-04** Amplification theorems scoped: ~758 lines of direct library + wide transitive base → several
  thousand-line port. Deferred until WS-A lands.
- **2026-12-04** Environment audit. `/Volumes/SSD990-2` is 100% full (3.9 GB free); the repo's README says a full
  build needs ~21 GB, so WS-V cannot run there. WS-A is safe: `Challenge` build artifacts are 19 MB. Machine load is
  ~160 on 14 cores, driven by the user's own research binaries (`thune_census`, `sweep_cm`, `rr-tower-dreg`) —
  do not add heavy builds while that persists. Plan for WS-V: isolated copy of the project on `/Volumes/SSD990`
  (271 GB free) sharing/copying the 7.6 GB Mathlib package dir, `lake build Solution.Machine` with limited
  parallelism, then `#print axioms` for the 63 names in `comparator-machine.json`. Launch only after WS-A completes
  and load normalizes.
- **2026-12-04** WS-B complete. Verdict: no formal written claim of a proof of P = BQP exists on the public
  record (three independent trackers agree; own arXiv/viXra search found nothing). The Nov 2026 "proven at MIT"
  rumor has no written claim and strengthened at every retelling with no new evidence; the MIT event was a
  lattice-cryptanalysis workshop, and the Nov 30 result was a *quantum* algorithm (opposite direction). Two
  substantive written claims audited line by line: Palmer arXiv:2510.02877 (a proposed modification of QM, not a
  theorem; conflates Hilbert-space dimension with description length; supplies no classical simulation) and
  Johansson–Larsson arXiv:1508.05027 (asserts Simon's problem "lies within P" relative to a "QSL oracle" that is
  strictly stronger than Simon's oracle — it returns a linear functional of s⊥ per query; the authors concede
  "the theorem does not apply"; unrepairable beyond the trivial restatement). Dyakonov and Levin: arguments, not
  proofs (Levin: "the reasons why QC must fail are by no means clear"). Real Nov 2026 results (AA conjecture;
  sub-exponential #SAT) do not touch P vs BQP. §9 of the report lists the constraints any genuine proof must meet.
- **2026-12-04** WS-C complete; every cited claim checked against a primary source. Key findings: (i) Algebrization —
  Aaronson–Wigderson Thm 5.11 gives oracles with BQP^A ⊄ BPP^Ã, so any proof of BQP ⊆ P must be non-algebrizing;
  AW do not address BQP vs PH, so Raz–Tal is neither evidence for nor against that barrier. (ii) Natural proofs —
  Razborov–Rudich: with no hardness assumption, natural proofs cannot prove exponential circuit lower bounds for
  discrete log (in BQP); barrier weaker for uniform P; does not obstruct BQP ⊆ P (an upper bound). (iii) AA 2026
  gives simulation on most inputs only; four reasons it does not touch BQP ⊆ P (§6.1). (iv) Claimed #SAT algorithms
  → sub-exponential simulation only for o(n·√log n) gates; still under examination by the Impagliazzo–Paturi–Williams
  group, who state their involvement is not certification. (v) Caveat on "post-quantum crypto untouched": the lattices
  repo's own Paper 1 claims galactic quasi-polynomial *quantum* algorithms for Module-LWE — not polynomial-time or
  practical, but "untouched" holds only for P = BQP by itself. Corrections adopted: Stony Brook AA proof is
  arXiv:2611.12795 (9 Nov 2026; Huffstutler, Miloschewsky, Podder); Aaronson–Gottesman 2004; Bravyi–Gosset 2016 is
  Clifford+T with few T gates (IQP: Shepherd–Bremner 2009, Bremner–Jozsa–Shepherd 2011); Proos–Zalka cover GF(p)
  only (binary fields: Kaye–Zalka 2005); Raz–Tal is ECCC TR18-107 / STOC 2019 / JACM 2022. Unverified items are
  flagged in the document. Note: the Conductor service refused the subagent's connection (file was new; no conflict).
- **2026-12-04** WS-D complete. Every route is obstructed-but-open (A1 counting, A2 tensor networks, A3 magic,
  B dequantization, E post-AA) or excluded/structural (A4 restricted models = boundary only, C collapse routes not
  easier — an oracle has P = NP ≠ BQP; D physics = no algorithm). Two barriers bind every route: non-relativizing
  AND non-algebrizing (AW Thm 5.11). Exact Clifford+T amplitude = fixed combination of eight #3-SAT counts (so exact
  is #P-hard); additive inverse-polynomial approximation is BQP-complete = the real target. Ranked shortlist: A1
  counting-exponent ladder (low plausibility; only route where 2026 results moved the exponent), E post-AA gaps
  (average-vs-worst, query-vs-time; low–moderate), B dequantize Shor-type (low; no candidate technique).
  Corrections adopted: the 2016 IQP paper is Bremner–Montanaro–Shepherd (no "Bremner–Montanaro–Owen" exists);
  regression dequantization is Gilyén–Lloyd–Tang (attribution of "Gilyén–Su–Low–Wu" unverified). All sub-exponential
  simulation bounds rest on unrefereed ETH-refutation preprints. Agent's unverified observation (flagged in file):
  influence estimation may be BQP-hard, which would make route E's time gap equivalent to the goal.
  WS-E decision: launch E-2 (computational) and E-3 (computational, well-posedness first); defer E-1 (Lean) — it
  needs amplitude-estimation/amplification machinery absent from the Challenge context, so it is not cheap.
- **2026-12-04** WS-A complete and INDEPENDENTLY VERIFIED (fresh build; `#print axioms` on all 8 session theorems
  lists only propext, Classical.choice, Quot.sound; no `axiom`/`native_decide`/`unsafe` anywhere in the file; the four
  earlier proofs byte-identical). Proven: `polyTime_subset_polySpace` (for any model k), `P_subset_PSPACE`, and the
  sheet's own `space_le_cost`. Technical insight that made it feasible: the reference's potential
  `pot c := c.fp + Σ frames (words still to write)` satisfies `pot c' ≤ pot c + cost` for every raw `step` transition
  with NO well-formedness invariant (text calls prepay result words in `entryCost`; `pop` drops them as it writes), so
  the proof induces directly on `exec` and dispenses with the reference's WellFormed/Gauge/path-induction/ITree layer
  (~2,900 of its ~5,700 lines). 42 private helper lemmas; sheet `sorry` count 63 → 55. Remaining estimates (agent's
  guesses): `uses_time_for_all`/`qubitsWithin_space` 200–300 lines (bank-width induction); `callCost_le_cost` ~100
  lines; weight lemmas heavy; `mapNames` transfers a separate project.
- **2026-12-04** WS-A2 complete and INDEPENDENTLY VERIFIED (build exit 0, 0 errors; all 11 session theorems
  axiom-clean; none at a `sorry` line; no forbidden constructs). Proven: `callCost_le_cost` (per-step
  `∑ q, askCost q · calls q ≤ own`, then induction on `exec`), `qubitsWithin_space` (invariant
  `bank.W = stackQubits stack` preserved by every step; `stackQubits ≤ Control.fp`; short-fuel branches extend to a
  `B.time` branch whose space covers the footprint), `uses_time_for_all` (assembles the two prior lemmas with
  `space ≤ cost ≤ time` and `askCost ≥ 1`). 23 new private helpers. Sheet `sorry` count 56 → 53; file 1340 lines;
  cumulative diff +993/−10.
- **2026-12-04** Account usage limit hit (resets 2026-12-05 12:21:45): WS-A3, WS-E-2, WS-E-3 died. Inspection: the Lean
  file was untouched by WS-A3 (byte-identical to the verified state); E-2 and E-3 left code/data but no reports.
  Main session then proved `exists_spelled` directly (private `bits_append_true` by list induction on
  `Nat.bits_append_bit`; witness `(ofBoolListLE (x ++ [true])).setWidth w`); verified: build exit 0, axioms clean,
  sheet `sorry` count 53 → 52, cumulative diff +1006/−11. Subagents unavailable until the reset; Lean work continues
  directly in the main session; E-2/E-3 reports to be salvaged from their artifacts or relaunched after the reset.
- **2026-12-04** E-3 report reconstructed from the interrupted agent's logs (`exp/e3/REPORT.md`): no cheap predictor of
  bad inputs; promise-problem density 4.3e-4. E-2 status note (`exp/e2/STATUS.md`): setup only, no scaling data.
- **2026-12-04** Main session proved `gate_mem_unitaryGroup` directly (verified: build exit 0, 0 new warnings, axioms
  clean, sheet `sorry` 52 → 51; file 1526 lines, cumulative diff +1181/−12). 15 private helper lemmas: `sum_bv1`,
  `inv_sqrt_two_mul_self`, `classicalU_selfAdjoint`, `classicalU_mem_unitaryGroup`, `gate_mat_unitary` (X/CNOT/Toffoli as
  involutive permutation matrices; H/S/T by explicit 2×2 computation), `pick_xor`, `pick_spread`, `setBitsOn`,
  `pick_setBitsOn`, `agreeOff_setBitsOn`, `eq_of_agreeOff_pick`, `onQubits_star`, `sum_fiber_pick`, `onQubits_unitary`
  (direct proof by reindexing the sum over the fibers of `pick q`; avoids the library's Lens theory). Required ONE new
  import in the Challenge header: `Batteries.Data.BitVec.Lemmas` (for `BitVec.getElem_ofFnLE`; a standard-library
  module, not the repo's `proof/` tree). Conductor returned 429 rate-limited at edit time; the path had `allow` on
  every prior check and no other writer existed.
- **2026-12-04** Main session proved `QCirc.sum_outProb` directly (verified: build exit 0, 0 new warnings, axioms
  clean, sheet `sorry` 51 → 50; file 1571 lines, cumulative diff +1227/−13). Helpers: `operator_unitary` (product of
  the placed gates' operators, by induction, `star_mul` + associativity), `sum_norm_sq_column` (a column of a
  unitary has norm 1, read off the diagonal of `U⋆U = 1`, cast ℝ→ℂ via `Complex.ofRealHom`), `final_apply`. The
  outputs partition the basis states through `Finset.sum_fiberwise` on `setWidth`. Layout fix: the gate-lemma helper
  block was moved above the circuits section (the sheet states `sum_outProb` before `gate_mem_unitaryGroup`), and
  `operator_unitary` cites the helpers directly. Conductor service was down (401) at edit time; logged.
- **2026-12-04** WS-V complete: the reference `Solution.Machine` builds and all 63 compared theorems are axiom-clean
  (0 `sorryAx`). The first attempt "failed" only on `interrupted system call` errors opening Mathlib oleans under
  load; the resumed build finished 2820/2820. The formalization is therefore faithful and machine-checked in this
  snapshot: the sheet's `BQP ⊆ P` is the real open problem.
- **2026-12-04** Deliverable (owner instruction: PRs are the deliverable). Branch `challenge-machine-inline-proofs`
  prepared in a fresh sparse clone of `anthropics/formal-math` at `/Volumes/SSD990/llm/tmp/opencode/p-vs-bqp/pr/formal-math`,
  based on the latest `main` (`6bb031d`; upstream had not touched `lattices/`), one commit (`93de617`), file identical to
  the verified one; rebuilt and re-audited there (exit 0, 1992 jobs, 14 theorems clean). Push blocked:
  `Permission to anthropics/formal-math.git denied to aburan28` (403); no fork exists. Per instruction, reported as a
  blocker rather than forking unasked. PR body drafted at `pr/PR_BODY.md`. The research-corpus checkout
  (`research-kb-sources/formal-math`) was restored to its committed state; the work lives in the branch and in
  `pr/challenge-machine.patch`. Research notes have no repository to belong to (to be decided by the owner).
- **2026-12-05 (UTC)** Owner directed the deliverables to the organisation's own repositories ("crypto-lean or knowledge base").
  * Knowledge corpus (`isogeny-labs/crypto-autoresearcher`, branch `opencode/p-vs-bqp-knowledge-20261205`, **PR 3571,
    MERGED 2026-12-05T04:09:22Z** by auto-merge; required checks `progress-fidelity` and `formal workspace` green;
    `pcc-gate` is red on every PR in that repo for unrelated artifact-manifest reasons): 3 `KN-OPEN` entries
    (`KN-OPEN-5ac560` BQP ⊆ P; `KN-OPEN-abf028` cheap predictor of the simulator's bad inputs; `KN-OPEN-700ea9`
    BQP-hardness of influence estimation) and 11 `KN-LIT` entries for the quantum-complexity sources, all absent before.
    Two identifiers corrected against the arXiv API before writing (quant-ph/9701001 is BBBV, not Bernstein–Vazirani;
    the recalled Aaronson–Wigderson ID belongs to another paper — cited by venue, identifier left empty).
    No `KN-FIND` (Coordinator-only promotion) and no session receipt (this was not a program skill session).
  * Lean (`aburan28/crypto-lean`, branch `feat/formal-math-machine-companion-20261204`, **PR 51**):
    `companions/formal-math-machine/`, a self-contained Lake workspace pinned to the `lattices` toolchain and Mathlib
    revision, requiring `anthropics/formal-math` at `6bb031d` (`subDir = "lattices"`). `FormalMathMachine/Machine.lean`
    is derived mechanically (`tools/derive_companion.py`) from the inline-proofs sheet: 50 unproved statements dropped,
    13 kept, reproduced byte-for-byte. Verified: build from scratch (1995 jobs, exit 0); 13 axiom reports clean;
    the repo's own gate on the companion `PASS 82 thm 0 trusted`; selftest passed. The root-project gate was killed
    three times by server restarts during heavy builds and was re-run at background priority.
  * Two slips, both cleaned: a `$G` variable that zsh does not word-split left the first commit unmade while the push
    created a stray branch on `aburan28/crypto-autoresearcher` (deleted); and the cross-fork PR failed because that
    repository is not a GitHub fork — switched to the org's convention of pushing `opencode/<slug>-<date>` to upstream.
