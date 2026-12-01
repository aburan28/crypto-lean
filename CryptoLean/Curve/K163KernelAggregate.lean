import CryptoLean.Curve.K163VeluEvaluation
import Mathlib.Algebra.Polynomial.HasseDeriv

/-!
# Kernel-product certificate interface for the K-163 Vélu aggregates

The native K-163 evaluator accumulates the first three elementary symmetric
sums of `zᵢ = 1 / (x + xᵢ)`.  This file proves the generic algebraic bridge
from that exact recurrence to the first three Hasse derivatives of

`h(T) = ∏ᵢ (T + xᵢ)`.

Consequently, a concrete certificate for the degree-22,820 kernel polynomial
and its three evaluations is sufficient to bind the exported aggregate values;
the theorem does not itself certify that concrete polynomial or prove that the
resulting point formula is an additive homomorphism.
-/

set_option autoImplicit false

open Polynomial

namespace CryptoLean.Curve.K163KernelAggregate

noncomputable section

variable {K : Type*} [Field K]

/-! ## Concrete Frobenius-orbit compression -/

def gapDegree : ℕ := 45641

def qFrobeniusScalar : ℕ := 7196

def qScalarPower : ℕ → ℕ
  | 0 => 1
  | n + 1 => (qScalarPower n * qFrobeniusScalar) % gapDegree

/-- Canonical representative of a nonzero residue after identifying `i` and
`-i`, matching equality of elliptic-curve x-coordinates. -/
def signedIndex (i : ℕ) : ℕ :=
  let r := i % gapDegree
  min r (gapDegree - r)

def qOrbitIndices (i : ℕ) : List ℕ :=
  (List.range 20).map fun j => signedIndex (i * qScalarPower j)

def qOrbitRepresentative (i : ℕ) : ℕ :=
  (qOrbitIndices i).foldl min gapDegree

/-- Exact signed period of the base-field Frobenius scalar on the
degree-45,641 kernel indices. -/
theorem qScalar_signed_period_is_twenty :
    qScalarPower 20 = gapDegree - 1 ∧
      (List.range 19).all (fun j =>
        qScalarPower (j + 1) != 1 && qScalarPower (j + 1) != gapDegree - 1) = true := by
  decide +kernel

/-- Arithmetic quotient after grouping the 22,820 nonzero x-coordinate
indices into signed-period-20 orbits. The separate concrete Frobenius-action
certificate is still required before applying this compression to K-163. -/
theorem kernel_half_size_orbit_factorization :
    (gapDegree - 1) / 2 = 1141 * 20 := by
  decide +kernel

/-- The three accumulators used by the signed Vélu evaluator. -/
@[ext] structure Aggregate3 where
  e1 : K
  e2 : K
  e3 : K

def Aggregate3.zero : Aggregate3 (K := K) := ⟨0, 0, 0⟩

/-- One elementary-symmetric update, in descending order. -/
def Aggregate3.step (a : Aggregate3 (K := K)) (z : K) : Aggregate3 (K := K) :=
  ⟨a.e1 + z, a.e2 + a.e1 * z, a.e3 + a.e2 * z⟩

private theorem Aggregate3.step_right_commutative :
    RightCommutative (Aggregate3.step (K := K)) := by
  constructor
  intro a z w
  ext <;> simp [Aggregate3.step] <;> ring

/-- The monic product whose roots are the negated listed abscissae. In
characteristic two these are the kernel abscissae themselves. -/
def kernelPolynomial : List K → K[X]
  | [] => 1
  | r :: roots => kernelPolynomial roots * (X + C r)

/-- The evaluator's three inverse-elementary accumulators. -/
def inverseAggregates (x : K) : List K → Aggregate3 (K := K)
  | [] => Aggregate3.zero
  | r :: roots =>
      (inverseAggregates x roots).step ((x + r)⁻¹)

/-- The literal left fold used by the native producer. -/
def producerInverseAggregates (x : K) (roots : List K) : Aggregate3 (K := K) :=
  roots.foldl (fun a r => a.step ((x + r)⁻¹)) Aggregate3.zero

private theorem foldl_cons_of_right_comm
    {A B : Type*} (f : A → B → A)
    (hcomm : ∀ a b c, f (f a b) c = f (f a c) b)
    (a : A) (b : B) (tail : List B) :
    (b :: tail).foldl f a = f (tail.foldl f a) b := by
  induction tail generalizing a b with
  | nil => rfl
  | cons c tail ih =>
      simp only [List.foldl]
      rw [hcomm]
      exact ih (f a c) b

/-- The producer's traversal order is immaterial: adjacent elementary-
symmetric updates commute. -/
theorem producerInverseAggregates_eq (x : K) (roots : List K) :
    producerInverseAggregates x roots = inverseAggregates x roots := by
  induction roots with
  | nil => rfl
  | cons r roots ih =>
      rw [producerInverseAggregates, foldl_cons_of_right_comm]
      · rw [← producerInverseAggregates, ih]
        rfl
      · intro a s t
        exact Aggregate3.step_right_commutative.right_comm a _ _

private theorem eval_hasseDeriv_one_mul_linear (h : K[X]) (r x : K) :
    (hasseDeriv 1 (h * (X + C r))).eval x =
      (hasseDeriv 1 h).eval x * (x + r) + h.eval x := by
  rw [hasseDeriv_mul]
  have had : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  rw [had]
  simp
  ring

private theorem eval_hasseDeriv_two_mul_linear (h : K[X]) (r x : K) :
    (hasseDeriv 2 (h * (X + C r))).eval x =
      (hasseDeriv 2 h).eval x * (x + r) + (hasseDeriv 1 h).eval x := by
  rw [hasseDeriv_mul]
  have had : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  rw [had]
  simp [hasseDeriv_C, hasseDeriv_X]
  ring

private theorem eval_hasseDeriv_three_mul_linear (h : K[X]) (r x : K) :
    (hasseDeriv 3 (h * (X + C r))).eval x =
      (hasseDeriv 3 h).eval x * (x + r) + (hasseDeriv 2 h).eval x := by
  rw [hasseDeriv_mul]
  have had : Finset.antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} := by decide
  rw [had]
  simp [hasseDeriv_C, hasseDeriv_X]
  ring

/-- The native three-register recurrence equals the first three normalized
Hasse derivatives of the complete kernel product, expressed without division.
The only hypothesis is that the evaluation input is not a listed root. -/
theorem inverseAggregates_mul_eval_eq_hasseDeriv
    (roots : List K) (x : K) (hx : ∀ r ∈ roots, x + r ≠ 0) :
    let h := kernelPolynomial roots
    let e := inverseAggregates x roots
    h.eval x * e.e1 = (hasseDeriv 1 h).eval x ∧
      h.eval x * e.e2 = (hasseDeriv 2 h).eval x ∧
      h.eval x * e.e3 = (hasseDeriv 3 h).eval x := by
  induction roots with
  | nil =>
      simp [kernelPolynomial, inverseAggregates, Aggregate3.zero,
        hasseDeriv_apply_one]
  | cons r roots ih =>
      have hr : x + r ≠ 0 := hx r (by simp)
      have htail : ∀ s ∈ roots, x + s ≠ 0 := by
        intro s hs
        exact hx s (by simp [hs])
      obtain ⟨ih1, ih2, ih3⟩ := ih htail
      simp only [kernelPolynomial, inverseAggregates, Aggregate3.step]
      rw [eval_mul, eval_add, eval_X, eval_C]
      rw [eval_hasseDeriv_one_mul_linear, eval_hasseDeriv_two_mul_linear,
        eval_hasseDeriv_three_mul_linear]
      constructor
      · field_simp
        linear_combination (x + r) * ih1
      constructor
      · field_simp
        linear_combination (x + r) * ih2 + ih1
      · field_simp
        linear_combination (x + r) * ih3 + ih2

private theorem kernelPolynomial_eval_ne_zero
    (roots : List K) (x : K) (hx : ∀ r ∈ roots, x + r ≠ 0) :
    (kernelPolynomial roots).eval x ≠ 0 := by
  induction roots with
  | nil => simp [kernelPolynomial]
  | cons r roots ih =>
      have hr : x + r ≠ 0 := hx r (by simp)
      have htail : ∀ s ∈ roots, x + s ≠ 0 := by
        intro s hs
        exact hx s (by simp [hs])
      simpa [kernelPolynomial, eval_mul] using mul_ne_zero (ih htail) hr

/-- Ratio form used by the signed point evaluator. -/
theorem inverseAggregates_eq_hasseDeriv_div
    (roots : List K) (x : K) (hx : ∀ r ∈ roots, x + r ≠ 0) :
    let h := kernelPolynomial roots
    let e := inverseAggregates x roots
    e.e1 = (hasseDeriv 1 h).eval x / h.eval x ∧
      e.e2 = (hasseDeriv 2 h).eval x / h.eval x ∧
      e.e3 = (hasseDeriv 3 h).eval x / h.eval x := by
  have hmul := inverseAggregates_mul_eval_eq_hasseDeriv roots x hx
  have hne := kernelPolynomial_eval_ne_zero roots x hx
  dsimp only at hmul hne ⊢
  obtain ⟨h1, h2, h3⟩ := hmul
  constructor
  · apply (eq_div_iff hne).2
    simpa [mul_comm] using h1
  constructor
  · apply (eq_div_iff hne).2
    simpa [mul_comm] using h2
  · apply (eq_div_iff hne).2
    simpa [mul_comm] using h3

/-- Direct certificate interface for the exact producer fold. -/
theorem producerInverseAggregates_eq_hasseDeriv_div
    (roots : List K) (x : K) (hx : ∀ r ∈ roots, x + r ≠ 0) :
    let h := kernelPolynomial roots
    let e := producerInverseAggregates x roots
    e.e1 = (hasseDeriv 1 h).eval x / h.eval x ∧
      e.e2 = (hasseDeriv 2 h).eval x / h.eval x ∧
      e.e3 = (hasseDeriv 3 h).eval x / h.eval x := by
  rw [producerInverseAggregates_eq]
  exact inverseAggregates_eq_hasseDeriv_div roots x hx

#print axioms inverseAggregates_mul_eval_eq_hasseDeriv
#print axioms inverseAggregates_eq_hasseDeriv_div
#print axioms producerInverseAggregates_eq_hasseDeriv_div
#print axioms qScalar_signed_period_is_twenty
#print axioms kernel_half_size_orbit_factorization

end

end CryptoLean.Curve.K163KernelAggregate
