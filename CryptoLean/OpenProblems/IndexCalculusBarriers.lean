import Mathlib

/-!
# Index-calculus cost barriers (prime-field / higher-genus ECDLP)

Two statements arising from the parallel index-calculus lead chase
(`RES-parallel-lead-chase-20261204`, workspace#365):

* **Proved — the linear-algebra-bypass barrier (lead I; cryptanalysis#1995).**
  In the fixed-genus `g ≥ 2` cover / theta-preimage index-calculus cost model, the
  balanced optimisation of the whole-solve cost exponent is
  `inf_{0 < β ≤ 1} max (σ + (g-1) - (g-2)·β)  (ℓ·β)`,
  where `β` is the factor-base size exponent, `σ ≥ 0` the residual-density
  (theta-hit) exponent and `ℓ ≥ 0` the linear-algebra cost exponent.
  `la_bypass_barrier` proves this is bounded below by `σ + 1` *for every* feasible
  `β`, for every `g ≥ 2`, every `σ ≥ 0` and every `ℓ ≥ 0` — **including a free
  linear-algebra stage `ℓ = 0`**. Hence the binding quantity sits on the
  relation-collection / residual side, not the linear-algebra side: no "prescribed
  residual inverse" (lowering `σ`, already covered: `σ = 0` gives the bound `1`) and
  no LA cleverness (lowering `ℓ`) moves the exponent below `1`, a fortiori not below
  Pollard rho's `1/2`. `la_bypass_cost_ge_one` is the `σ = 0` reading: the cost
  exponent is `≥ 1` unconditionally.

  This is a tight, elementary fact (equality `σ + 1` is attained at `β = 1`), not an
  asymptotic ECDLP result: it certifies that the named escape hatch of
  cryptanalysis#1995 cannot work, nothing more.

* **Open — per-summand degree additivity (lead C; KM3-SPEC-LADDER replacement).**
  The parallel chase measured that the specialisation-monotonicity route is dead:
  the no-fall / solving degree `d_F m t` of the PKM/Semaev tower grows like `~ m·t`,
  with no specialisation dropping it by exactly one. `PKMDegreeAdditivity` states the
  replacement conjecture — that the *actual* tower solving-degree function satisfies
  `d_F (m-1) t + t ≤ d_F m t` — as an open `Prop` over an abstract `d_F`. It is **NOT
  proved here**; it is recorded as the open object a lower bound on the tower solving
  degree would have to establish.

Nothing in this file is an ECDLP speedup. The first result is a barrier (a negative
result); the second is an unproved conjecture.
-/

namespace CryptoLean.IndexCalculusBarriers

open scoped Classical

/-- **Linear-algebra-bypass barrier.** For a fixed-genus `g ≥ 2` cover index calculus
with residual-density exponent `σ ≥ 0`, linear-algebra exponent `ℓ ≥ 0` and
factor-base size exponent `β ∈ (0, 1]`, the per-regime cost exponent
`max (σ + (g-1) - (g-2)·β) (ℓ·β)` is at least `σ + 1`.

The collection term alone already dominates: `σ + (g-1) - (g-2)·β - (σ + 1)
= (g-2)·(1-β) ≥ 0`, since `g - 2 ≥ 0` and `1 - β ≥ 0`. The linear-algebra term sits
inside the `max`, so it can only raise the value — a free LA stage (`ℓ = 0`) does not
help. -/
theorem la_bypass_barrier
    (g σ ℓ β : ℝ) (hg : 2 ≤ g) (_hσ : 0 ≤ σ) (_hℓ : 0 ≤ ℓ)
    (_hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    σ + 1 ≤ max (σ + (g - 1) - (g - 2) * β) (ℓ * β) := by
  have hcollect : σ + 1 ≤ σ + (g - 1) - (g - 2) * β := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ g - 2) (by linarith : (0:ℝ) ≤ 1 - β)]
  exact le_trans hcollect (le_max_left _ _)

/-- The `σ = 0` reading of `la_bypass_barrier`: with no assumption on the residual
density, the cover index-calculus cost exponent is at least `1` for every feasible
`β`, `g ≥ 2` and `ℓ ≥ 0`. In particular it never reaches Pollard rho's exponent `1/2`. -/
theorem la_bypass_cost_ge_one
    (g ℓ β : ℝ) (hg : 2 ≤ g) (hℓ : 0 ≤ ℓ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    (1 : ℝ) ≤ max (g - 1 - (g - 2) * β) (ℓ * β) := by
  have h := la_bypass_barrier g 0 ℓ β hg le_rfl hℓ hβ0 hβ1
  simpa using h

/-- The bound is tight: at `β = 1` the collection term equals exactly `σ + 1`, so the
lower bound `σ + 1` of `la_bypass_barrier` is attained whenever the linear-algebra
term does not exceed it (`ℓ ≤ σ + 1`). Hence the infimum over `β ∈ (0,1]` is `σ + 1`. -/
theorem la_bypass_collection_eq_at_one (g σ : ℝ) :
    σ + (g - 1) - (g - 2) * 1 = σ + 1 := by ring

/-- **OPEN (not proved here).** Per-summand degree-additivity conjecture for the
PKM/Semaev tower solving degree `d_F m t` (arity `m`, tower depth `t`): the replacement
for the refuted specialisation-monotonicity ladder (KM3-SPEC-LADDER). The parallel
chase (lead C) measured `d_F m t ~ m·t` and refuted any one-step specialisation drop;
this is the lower-bound shape a real solving-degree bound would have to establish.
Stated over an abstract `d_F`; asserting it for the actual tower is the open problem. -/
def PKMDegreeAdditivity (d_F : ℕ → ℕ → ℕ) : Prop :=
  ∀ m t : ℕ, 2 ≤ m → 1 ≤ t → d_F (m - 1) t + t ≤ d_F m t

end CryptoLean.IndexCalculusBarriers
