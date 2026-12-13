Title: lattices: prove 13 statements of Challenge/Machine inline

## What

Fills 13 of the 63 `sorry`s in `lattices/Challenge/Machine.lean` with proofs that use only what the file imports
(no imports from `proof/`). The statements are unchanged; 50 `sorry`s remain, including `BQP ⊆ P` (open).

| Statement | Route |
|---|---|
| `P_subset_BPP`, `BPP_subset_BQP` | same program, weaker demand on success / relaxed model admission |
| `PolyTime.onAllAnswers_subset_onTrueAnswers`, `PolySpace.…` | `SolvedBy → WonBy`, `SolvedInSpace → WonInSpace` |
| `polyTime_subset_polySpace`, `P_subset_PSPACE` | `space ≤ cost` on every branch |
| `Crypto.Prog.space_le_cost` | direct induction on `exec` with the potential `pot c := c.fp + Σ frames (words pending)`. It satisfies `pot c' ≤ pot c + cost` for every raw `step` transition with **no well-formedness invariant** (a text call prepays its result words in `entryCost`; `pop` drops them as it writes), so the WellFormed/Gauge/path-induction/ITree layer of the reference proof is not needed. 42 private helper lemmas. |
| `callCost_le_cost`, `qubitsWithin_space`, `uses_time_for_all` | per-step call tally; bank-width invariant `bank.W = stackQubits stack`; assembly |
| `exists_spelled` | witness `x ++ [true]`, by induction on `Nat.bits_append_bit` |
| `gate_mem_unitaryGroup` | each gate matrix unitary (X/CNOT/Toffoli as involutive permutation matrices; H/S/T by explicit 2×2 computation); `onQubits` preserves unitarity for injective placements, by reindexing over the fibers of `pick q` |
| `QCirc.sum_outProb` | the operator is a product of unitaries; a column of a unitary has norm 1; outputs partition the basis by `setWidth` |

One import is added to the header: `Batteries.Data.BitVec.Lemmas` (for `BitVec.getElem_ofFnLE`).

## Verification

- `lake build Challenge.Machine` succeeds (Lean `v4.34.1`, Mathlib `d13f23b7`), no new warnings.
- `#print axioms` on each of the 13 theorems lists only `propext`, `Classical.choice`, `Quot.sound`.
- No `axiom`, `native_decide` or `unsafe` anywhere in the file.

## For the maintainers

The README specifies the `Challenge` module as statements only, with `Solution` proving them from the library, and
Comparator checking the correspondence. This PR keeps the statements byte-identical and adds the proofs inline; if
you would rather keep `Challenge/` sorry-only, the same proofs can move to a separate module (e.g. a new library
imported by nothing, or a `Solution/`-style module) — say which shape you prefer and I will restructure. The
`space ≤ cost` route may also be of interest on its own as a shorter alternative to the reference argument.
