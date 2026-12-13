# Companion: the proved statements of the `lattices` challenge sheet

A self-contained Lake workspace that proves, in Lean 4 and from the definitions alone, thirteen
statements of `Challenge/Machine.lean` from the `lattices` project of
[`anthropics/formal-math`](https://github.com/anthropics/formal-math). The statements keep the
names and types they have on that sheet. Among them are the containments `P ⊆ BPP ⊆ BQP` and
`P ⊆ PSPACE` for the machine model of that project.

**This does not touch `Machine.BQP ⊆ Machine.P`.** That statement, which the sheet also carries,
is an open problem (equivalently `P = BQP`); nothing here approaches it. The companion exists to put
machine-checked facts and the research record around that question into this repository.

## The statements proved here

| Statement | Content |
|---|---|
| `P_subset_BPP`, `BPP_subset_BQP` | the same program with a weaker demand on success, or admitted by a larger model |
| `PolyTime.onAllAnswers_subset_onTrueAnswers`, `PolySpace.…` | bounds holding for all oracle answers hold for true answers |
| `polyTime_subset_polySpace`, `P_subset_PSPACE` | time bounds space, for either model |
| `Crypto.Prog.space_le_cost` | on every branch of a run, space is at most cost |
| `callCost_le_cost` | the cost covers every oracle call at its price |
| `qubitsWithin_space`, `uses_time_for_all` | a space bound bounds the qubits; a time bound bounds everything |
| `exists_spelled` | every string shorter than the query width is spelled by a query |
| `gate_mem_unitaryGroup` | a gate on distinct qubits is unitary on the bank |
| `QCirc.sum_outProb` | the output probabilities of a circuit sum to one |

Fifty other statements of the sheet are unproved here and are not restated.

`space ≤ cost` is proved by induction on `exec` with the potential `pot c := c.fp + Σ frames (words
pending)`. It satisfies `pot c' ≤ pot c + cost` for every raw `step` transition without any
well-formedness invariant: a text call prepays its result words in `entryCost`, and `pop` drops them
as it writes. The reference proof in the `lattices` repository goes through a WellFormed, Gauge and
ITree layer instead; that layer is not used here.

## Build and audit

```
cd companions/formal-math-machine
lake exe cache get                         # Mathlib's prebuilt files for the pinned revision
lake build
lake env lean tools/lean/PrintAxioms.lean  # one axiom report per statement
```

Recorded on 2026-12-05 (UTC), Lean `v4.34.1`, Mathlib `d13f23b7`, `anthropics/formal-math` `6bb031d`:

- `lake build` from scratch, with Mathlib from cache: `Build completed successfully (1995 jobs)`,
  exit 0, no errors or warnings (`evidence/build.log`).
- Thirteen axiom reports, each `[propext, Classical.choice, Quot.sound]`; no `sorryAx`, no other
  axiom (`evidence/axioms.txt`).
- Independent audit of the reference proofs of the same project (`Solution.Machine`, 63 compared
  theorems): builds, and every theorem depends only on the same three axioms
  (`evidence/reference-solution-audit.txt`).

`tools/proof-gate.sh` at the repository root discovers this directory as a Lean project and audits
it with the others. The file `tools/lean/PrintAxioms.lean` is outside the gate's inventory by path.

## How the module is derived

`FormalMathMachine/Machine.lean` is not typed by hand:

1. `challenge/inline-proofs.patch` applies to `lattices/Challenge/Machine.lean` of
   `anthropics/formal-math` at `6bb031d` and yields the sheet with the thirteen proofs inline
   (1571 lines; 50 statements still `by sorry`).
2. `python3 tools/derive_companion.py <that file> FormalMathMachine/Machine.lean` drops every
   statement that is still unproved, with its doc comment and any `… in` line whose body it was,
   and replaces the module docstring. It refuses to write a file containing `sorry`,
   `native_decide`, an `axiom`, or an unbalanced namespace structure.

Both steps were checked: the patched sheet is byte-identical to the one the companion was cut from,
and the script reproduces the committed module byte-for-byte.

## Experimental record

- **Question.** Which statements of the challenge sheet can be proved from the definitions alone,
  and does any of them bear on `BQP ⊆ P`?
- **Acceptance criteria.** Each statement is proved with its type unchanged; `lake build` passes at
  the pinned versions; `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`.
- **Observations.** Thirteen statements meet the criteria (table above, evidence files). The
  reference proofs of the project were rebuilt and audited: 63 theorems, same three axioms.
- **Assumptions.** The `CryptoDefs` and `ConsistencyDefs` definitions at `6bb031d` model what they
  say. This is supported, not proven, by the reference theorems `Machine.P = TM2.P`,
  `Machine.BQP = TM2.BQP` and their companions in that audit.
- **Conclusions.** The thirteen statements hold in that model. `Machine.BQP ⊆ Machine.P` is
  untouched and open. Because the model's `BQP` equals the textbook `BQP`, a proof of that statement
  in this model would be the real thing.
- **Negative results.** Fifty statements remain unproved here, including everything that needs the
  `mapNames` transfer machinery, error amplification, and the weight lemmas. The #SAT scaling
  experiment produced no data (`research/exp/e2/STATUS.md`). The bad-input experiment found no
  cheap predictor of where the Aaronson–Ambainis simulator errs (`research/exp/e3/REPORT.md`).
- **What would change the conclusions.** A failing rebuild at the pinned versions; an axiom report
  naming anything else; a defect in the definitions, which the reference audit would share.
- **Failed attempts kept for the record.** A first derivation left a dangling `variable (P) in`
  whose body had been deleted, and the build failed on the next `end`; `derive_companion.py` now
  removes such lines. A first audit file sat inside the library glob with a doc comment before a
  command; it is now under `tools/lean/`.
- **Versions.** `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`. Timestamps in this record
  and in `evidence/` come from `date -u` or from commits.
- **Next discriminating action.** None is needed for these statements. For the open question, see
  `research/attack-routes.md`; every route it lists is obstructed or excluded.

## Research record

| File | Content |
|---|---|
| `research/program-log.md` | the program's rules, ledger and decision log |
| `research/audit-claimed-proofs.md` | audit of claimed proofs of `P = BQP`; none survives |
| `research/barriers-writeup.md` | relativization, algebrization, natural proofs, the 2026 results |
| `research/attack-routes.md` | routes toward `BQP ⊆ P` and their obstructions |
| `research/exp/e3/` | bad inputs of the Aaronson–Ambainis simulator: code, logs, results, report |
| `research/exp/e2/` | #SAT instances from circuits: code, logs, status (no results) |

The reports cite primary sources by arXiv or ECCC identifier. Copies of fetched third-party papers
are not redistributed.

## Relation to upstream

Upstream, the `Challenge` module states and the `Solution` module proves; the sheet is meant to
carry its `sorry`s. The inline-proofs version of the sheet is kept as `challenge/inline-proofs.patch`
with a drafted description in `challenge/UPSTREAM_PR_BODY.md`. It was not submitted: the account
used has no push access to `anthropics/formal-math` and owns no fork. The distilled form of the
question and its sources landed in the knowledge corpus instead
(`isogeny-labs/crypto-autoresearcher` PR 3571, merged 2026-12-05: `KN-OPEN-5ac560` and derived
entries).
