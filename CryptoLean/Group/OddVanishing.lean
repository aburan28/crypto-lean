import Mathlib.Tactic

set_option autoImplicit false
noncomputable section
open scoped BigOperators

/-!
Odd vanishing for the Riemann relation output over half-period indices.

For theta nulls `n` of a ppav and characteristics `a`, `b` over `(Z/2)^g`,
the Riemann relation (isogeny_algos `theta_g::fundamental_squares_g`) gives

    theta[a/2, b/2](0)^2 = sum_c (-1)^(b.c) * n_c * n_(c+a).

Reindexing `c ↦ c + a` (a bijection, and `(c+a)+a = c` in characteristic 2)
shows the output equals `(-1)^(a.b)` times itself; hence when `a.b` is odd
and `2` is invertible the output is `0` identically - independent of the
nulls `n`. This is the identity behind the "odd vanishing is vacuous"
diagnostic in research/g3_p2_toy_gate_round2_20261209 (session log
2026-12-10): the odd entries of `fundamental_squares_g` cannot certify the
input nulls; the load-bearing checks there are the even-entry non-vanishing
and the monomial exactness.
-/

namespace CryptoLean.Group.OddVanishing

/-- `sign R x = (-1)^x` for `x : ZMod 2`, in any commutative ring. -/
def sign (R : Type*) [CommRing R] (x : ZMod 2) : R := if x = 0 then 1 else -1

theorem sign_zero (R : Type*) [CommRing R] : sign R 0 = 1 := by
  simp [sign]

theorem sign_one (R : Type*) [CommRing R] : sign R 1 = -1 := by
  simp [sign]

/-- Multiplicativity: `sign R (x + y) = sign R x * sign R y` on `ZMod 2`. -/
theorem sign_add (R : Type*) [CommRing R] (x y : ZMod 2) :
    sign R (x + y) = sign R x * sign R y := by
  have h0 : sign R (0 : ZMod 2) = 1 := sign_zero R
  have h1 : sign R (1 : ZMod 2) = -1 := sign_one R
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h x with rfl | rfl <;> rcases h y with rfl | rfl <;> simp [h0, h1, h11]

/-- In characteristic 2, `x + x = 0`. -/
theorem add_self_zmod_two (x : ZMod 2) : x + x = 0 := by
  revert x
  decide

/-- **The reindexing identity.** With the half-period index group
`(Fin g → ZMod 2)` (componentwise addition, XOR) and the parity dot product
`b.c = sum_i b_i * c_i`, the Riemann relation output

    S(a, b) := sum_c sign R (b.c) * n_c * n_(c+a)

satisfies `S(a, b) = sign R (b.a) * S(a, b)` - the summand reindexing
`c ↦ c + a` is a bijection and `(c+a)+a = c`. -/
theorem riemann_out_sign (g : ℕ) (R : Type*) [CommRing R]
    (n : (Fin g → ZMod 2) → R) (a b : Fin g → ZMod 2) :
    (∑ c : Fin g → ZMod 2, sign R (∑ i, b i * c i) * n c * n (c + a)) =
      sign R (∑ i, b i * a i) *
        (∑ c : Fin g → ZMod 2, sign R (∑ i, b i * c i) * n c * n (c + a)) := by
  have hdot : ∀ x y : Fin g → ZMod 2,
      (∑ i, b i * (x + y) i) = (∑ i, b i * x i) + (∑ i, b i * y i) := by
    intro x y
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have haa : a + a = 0 := by
    ext i
    exact add_self_zmod_two (a i)
  have hcca : ∀ c : Fin g → ZMod 2, (c + a) + a = c := by
    intro c
    rw [add_assoc, haa, add_zero]
  let e : (Fin g → ZMod 2) ≃ (Fin g → ZMod 2) :=
    { toFun := fun c => c + a
      invFun := fun c => c - a
      left_inv := fun c => by ext i; simp
      right_inv := fun c => by ext i; simp }
  calc
    (∑ c : Fin g → ZMod 2, sign R (∑ i, b i * c i) * n c * n (c + a))
    _ = ∑ c : Fin g → ZMod 2,
        sign R (∑ i, b i * (c + a) i) * n (c + a) * n ((c + a) + a) := by
      exact (Equiv.sum_comp e
        (fun c => sign R (∑ i, b i * c i) * n c * n (c + a))).symm
    _ = ∑ c : Fin g → ZMod 2,
        sign R ((∑ i, b i * c i) + (∑ i, b i * a i)) * n (c + a) * n c := by
      apply Finset.sum_congr rfl
      intro c _
      rw [hdot, hcca c]
    _ = sign R (∑ i, b i * a i) *
        (∑ c : Fin g → ZMod 2, sign R (∑ i, b i * c i) * n c * n (c + a)) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      rw [sign_add R]
      ring

/-- **Odd vanishing.** When `a.b` is odd (i.e. `sum_i b_i a_i = 1` in
`ZMod 2`, equivalently `popcount(a & b)` is odd) and `2` is invertible in
`R`, the Riemann relation output is `0` for every null vector `n` - the odd
entries carry no information about the nulls. -/
theorem odd_vanishes (g : ℕ) (R : Type*) [CommRing R] [Invertible (2 : R)]
    (n : (Fin g → ZMod 2) → R) (a b : Fin g → ZMod 2)
    (hodd : (∑ i, b i * a i : ZMod 2) = 1) :
    ∑ c : Fin g → ZMod 2, sign R (∑ i, b i * c i) * n c * n (c + a) = 0 := by
  have h := riemann_out_sign g R n a b
  rw [hodd, sign_one R] at h
  -- h : S = -1 * S, hence 2 * S = 0; injectivity of (2 * ·) (2 is a unit)
  -- gives S = 0.
  have h2 :
      (2 : R) * (∑ c : Fin g → ZMod 2, sign R (∑ i, b i * c i) * n c * n (c + a)) = 0 := by
    linear_combination h
  have hU : IsUnit (2 : R) := isUnit_of_invertible _
  exact IsUnit.mul_right_injective hU (by simpa using h2)

end CryptoLean.Group.OddVanishing

end
