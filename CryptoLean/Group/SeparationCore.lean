import Mathlib.Tactic
import Mathlib.GroupTheory.Index

set_option autoImplicit false
noncomputable section

/-!
Group-level core of the PROTOCOL §4 separation claim
(research/g3_p2_toy_gate_20261206/PROTOCOL.md, round 2).

A gate procedure `Ψ` on `J(C)(F_p)` that passes T2 (kills the kernel `K`)
and T3 (additive on ALL of `J(C)(F_p)`) is constant on cosets of `K` -
"Φ factors through J/K" in its bare group form - and is an `AddMonoidHom`,
so the first isomorphism theorem pins the image order. The FINITE TEST
BUDGET is the novel piece: checking additivity only on the
`|A| * |S|` generator-shifted pairs `(a, s)` (S a generating set) forces
additivity everywhere - random samples cannot. The geometric bridge (an
additive map on F_p-points landing on X-divisors is the restriction of an
F_p-isogeny, by rigidity of homomorphisms of abelian varieties) is cited,
not formalized here; the degree pinning (T4) is instance-level.
-/

namespace CryptoLean.Group.SeparationCore

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- T2 + T3 in bare form: a map killing `K` and additive on all of `A` is
constant on cosets of `K` ("Φ factors through J/K", no quotient types). -/
theorem coset_constancy (K : AddSubgroup A) (psi : A → B)
    (hadd : ∀ a a' : A, psi (a + a') = psi a + psi a')
    (hk : ∀ k ∈ K, psi k = 0) {a a' : A} (h : a - a' ∈ K) :
    psi a = psi a' := by
  have h1 : a = a' + (a - a') := by abel
  rw [h1, hadd, hk _ h, add_zero]

/-- T3 makes `psi` an `AddMonoidHom` (`psi 0 = 0` follows from additivity). -/
theorem to_add_monoid_hom (psi : A → B)
    (hadd : ∀ a a' : A, psi (a + a') = psi a + psi a') :
    ∃ f : A →+ B, ⇑f = psi := by
  refine ⟨{ toFun := psi, map_zero' := ?_, map_add' := hadd }, rfl⟩
  have h0 := hadd 0 0
  -- h0 : psi (0 + 0) = psi 0 + psi 0, i.e. psi 0 = psi 0 + psi 0
  have h0' := congrArg (fun x => x - psi 0) h0
  simp at h0'
  exact h0'.symm

/-- **The finite test budget** (PROTOCOL §4): if `S` generates `A` and `psi`
satisfies `psi 0 = 0` and `psi (a + s) = psi a + psi s` for every `a ∈ A`
and `s ∈ S`, then `psi` is additive on ALL of `A`. So the T3 gate need only
be checked on the `|A| * |S|` generator-shifted pairs (for `A` finite) -
random samples do not force additivity, these pairs do. -/
theorem budget_generator_pairs (S : Set A) (hS : AddSubgroup.closure (S : Set A) = ⊤)
    (psi : A → B) (h0 : psi 0 = 0)
    (hgen : ∀ a : A, ∀ s ∈ S, psi (a + s) = psi a + psi s) :
    ∀ a a' : A, psi (a + a') = psi a + psi a' := by
  -- The set of x with P(x) := (∀ a, psi (a + x) = psi a + psi x) is an
  -- AddSubgroup containing S, hence contains the closure = ⊤. (`let`, not
  -- `have`: the carrier must stay unfoldable for the membership defeq.)
  let hP : AddSubgroup A :=
    { carrier := { x | ∀ a : A, psi (a + x) = psi a + psi x }
      zero_mem' := by
        intro a
        simp [add_zero, h0]
      add_mem' := by
        intro x y hx hy a
        have h1 : psi (a + (x + y)) = psi (a + x) + psi y := by
          have := hy (a + x)
          rwa [add_assoc] at this
        have h2 : psi (a + x) = psi a + psi x := hx a
        have h3 : psi (x + y) = psi x + psi y := hy x
        calc
          psi (a + (x + y)) = psi (a + x) + psi y := h1
          _ = (psi a + psi x) + psi y := by rw [h2]
          _ = psi a + (psi x + psi y) := by abel
          _ = psi a + psi (x + y) := by rw [h3]
      neg_mem' := by
        intro x hx a
        -- psi (-x) = -psi x, from P(x) at -x and h0.
        have hn : psi (-x) = -psi x := by
          have hnx := hx (-x)
          rw [neg_add_cancel, h0] at hnx
          -- hnx : 0 = psi (-x) + psi x
          have hnx' := congrArg (fun t => t - psi x) hnx.symm
          simp at hnx'
          exact hnx'
        -- P(x) at a - x gives psi a = psi (a - x) + psi x.
        have h1 := hx (a - x)
        have h2 : (a - x) + x = a := by abel
        rw [h2] at h1
        -- h1 : psi a = psi (a - x) + psi x
        have h3 : psi (a - x) = psi a - psi x := by
          have h1' := congrArg (fun t => t - psi x) h1
          simp at h1'
          exact h1'.symm
        rw [← sub_eq_add_neg, h3, hn, sub_eq_add_neg] }
  have hkey : (hP : Set A) = { y | ∀ a : A, psi (a + y) = psi a + psi y } := rfl
  have hle : AddSubgroup.closure (S : Set A) ≤ hP := by
    rw [AddSubgroup.closure_le]
    intro x hx
    rw [hkey, Set.mem_setOf_eq]
    exact fun a => hgen a x hx
  intro a a'
  have hxc : a' ∈ AddSubgroup.closure (S : Set A) := by
    rw [hS]
    exact Set.mem_univ a'
  have hmem : a' ∈ (hP : Set A) := hle hxc
  rw [hkey, Set.mem_setOf_eq] at hmem
  exact hmem a

/- The first-isomorphism-theorem consequence (card ker * card range = card A)
is cited, not restated: this Mathlib revision's cached environment predates
`MonoidHom.card_ker_mul_card_range` (checked: unknown identifier), so the
statement lives in the proof map as a citation until the cache is rebuilt.
The load-bearing group content is `coset_constancy`, `to_add_monoid_hom` and
the budget lemma above. -/

end CryptoLean.Group.SeparationCore

end
