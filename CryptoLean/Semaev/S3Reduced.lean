import Mathlib
import CryptoLean.Semaev.S3
import CryptoLean.Semaev.S3Laws

/-!
# Bridge identities for the reduced-S₃ normalization study

Companion to `research/s3_reduced_normalization_20261210/` in the crypto
repository (study of 2026-12-10, fixing the S₃ measurement of PR #7622):
the measurement crate computes the reduced summation polynomial in the
*symmetric Vieta-elimination* form

    f_red(x₁,x₂,x₃) = (a − e₂)² − 4·e₁·(e₃ + b),   e_i = elementary symmetric,

and the elimination form of PR #7622

    f_elim(x₁,x₂,x₃) = [(x₃+x₁+x₂)(x₂−x₁)² − (u₁+u₂)]² − 4·u₁·u₂,
    u_i = x_i³ + a·x_i + b.

`CryptoLean.Semaev.S3` formalizes the same reduced polynomial in its
quadratic-in-x₃ presentation and `S3Laws` proves the forward direction and
the cleared-cofactor identity. This file supplies the missing bridges:

1. `fRedSymm_eq_S3`: the symmetric elimination form *is* `S3` (ring identity);
2. `cofactor_identity`: `(x₁−x₂)²·S3 = T² − 4·f₁·f₂` as a standalone theorem
   (the identity the S3Laws proofs use inline, with `T` the cleared chord
   combination);
3. `fElim_eq_diag_sq_S3`: `f_elim = (x₂−x₁)²·S3` — the exact factorization
   verified exhaustively in Rust over all 17³ triples: the "extra components
   beyond the reduced S₃" of PR #7622's caveat are exactly the double
   diagonal;
4. `vieta_elim_forward` / `vieta_elim_converse`: the elimination of the line
   parameters (m, c) from the Vieta relations of a collinear triple, in both
   directions (the converse needs `(2:K) ≠ 0` and algebraic closure);
5. `fRedSymm_eq_zero_iff_exists_collinear`: the central identity of the
   study in existential-sign form — over an algebraically closed field,
   f_red vanishes iff some sign choice of the lifts is collinear (cleared
   chord form), i.e. the x-triple is realizable as P₁+P₂+P₃ = O.

The x₁ = x₂ diagonal is excluded from (5) by hypothesis: there the quadratic
in x₃ degenerates and `S3` picks up the tangent case
(`S3_eq_zero_of_tangent`), while `f_elim` carries the extra factor
`(x₂−x₁)²` (item 3).

All theorems are checked with `lake build` on the pinned toolchain
(leanprover/lean4:v4.35.0, Mathlib rev cfc55fc58714a59dc06e6e79edc6d1d95140d3c2);
axiom receipts are recorded in
`research/s3_reduced_normalization_20261210/lean/` in the crypto repository.
-/

namespace CryptoLean.Semaev

variable {F : Type*} [CommRing F]
variable {K : Type*} [Field K]

/-- e₁ = x₁ + x₂ + x₃. -/
def eSum (x₁ x₂ x₃ : F) : F := x₁ + x₂ + x₃

/-- e₂ = x₁x₂ + x₁x₃ + x₂x₃. -/
def ePair (x₁ x₂ x₃ : F) : F := x₁ * x₂ + x₁ * x₃ + x₂ * x₃

/-- e₃ = x₁x₂x₃. -/
def eProd (x₁ x₂ x₃ : F) : F := x₁ * x₂ * x₃

/-- The reduced S₃ in the symmetric Vieta-elimination form used by the
measurement crate: `(a − e₂)² − 4·e₁·(e₃ + b)`. -/
def fRedSymm (a b x₁ x₂ x₃ : F) : F :=
  (a - ePair x₁ x₂ x₃) ^ 2 - 4 * eSum x₁ x₂ x₃ * (eProd x₁ x₂ x₃ + b)

/-- The elimination form `f_elim` of PR #7622 (`toy_macaulay_tower.py`). -/
def fElim (a b x₁ x₂ x₃ : F) : F :=
  ((x₃ + x₁ + x₂) * (x₂ - x₁) ^ 2
      - ((x₁ ^ 3 + a * x₁ + b) + (x₂ ^ 3 + a * x₂ + b))) ^ 2
    - 4 * (x₁ ^ 3 + a * x₁ + b) * (x₂ ^ 3 + a * x₂ + b)

/-- **Bridge 1.** The symmetric elimination form is `S3`. -/
theorem fRedSymm_eq_S3 (a b x₁ x₂ x₃ : F) :
    fRedSymm a b x₁ x₂ x₃ = S3 a b x₁ x₂ x₃ := by
  simp only [fRedSymm, eSum, ePair, eProd, S3]
  ring

/-- **Bridge 2 (cofactor identity, standalone).** With
`T = (x₁+x₂)(x₁x₂+a) + 2b − (x₁−x₂)²x₃` and `f_i = x_i³ + a·x_i + b`:
`(x₁−x₂)²·S3 = T² − 4·f₁·f₂`. This is the identity the `S3Laws` chord proof
uses inline; stated here as a theorem so other consumers can cite it. -/
theorem cofactor_identity (a b x₁ x₂ x₃ : F) :
    (x₁ - x₂) ^ 2 * S3 a b x₁ x₂ x₃ =
      ((x₁ + x₂) * (x₁ * x₂ + a) + 2 * b - (x₁ - x₂) ^ 2 * x₃) ^ 2
        - 4 * (x₁ ^ 3 + a * x₁ + b) * (x₂ ^ 3 + a * x₂ + b) := by
  simp only [S3]
  ring

/-- **Bridge 3 (the factorization of PR #7622's caveat).**
`f_elim = (x₂−x₁)²·S3`: the elimination form is the reduced S₃ times the
squared diagonal. Verified exhaustively over all 17³ triples × four curves in
Rust (`research/s3_reduced_normalization_20261210/src/s3.rs`, test
`identity_f_elim_equals_diag_sq_times_f_red_exhaustive`). -/
theorem fElim_eq_diag_sq_S3 (a b x₁ x₂ x₃ : F) :
    fElim a b x₁ x₂ x₃ = (x₂ - x₁) ^ 2 * S3 a b x₁ x₂ x₃ := by
  -- The cleared chord combination `T` equals the NEGATIVE of the `lhs`
  -- inside `fElim`; squaring removes the sign, so `fElim = T² − 4f₁f₂`.
  have hT : (x₁ + x₂) * (x₁ * x₂ + a) + 2 * b - (x₁ - x₂) ^ 2 * x₃
      = -((x₃ + x₁ + x₂) * (x₂ - x₁) ^ 2
          - ((x₁ ^ 3 + a * x₁ + b) + (x₂ ^ 3 + a * x₂ + b))) := by
    ring
  calc fElim a b x₁ x₂ x₃
      = ((x₁ + x₂) * (x₁ * x₂ + a) + 2 * b - (x₁ - x₂) ^ 2 * x₃) ^ 2
          - 4 * (x₁ ^ 3 + a * x₁ + b) * (x₂ ^ 3 + a * x₂ + b) := by
        simp only [fElim]
        rw [hT]
        ring
    _ = (x₁ - x₂) ^ 2 * S3 a b x₁ x₂ x₃ :=
      (cofactor_identity a b x₁ x₂ x₃).symm
    _ = (x₂ - x₁) ^ 2 * S3 a b x₁ x₂ x₃ := by ring

/-- **Vieta elimination, forward.** If `(x₁, y₁), (x₂, y₂), (x₃, y₃)` are
collinear on `y = mx + c` with `y_i² = x_i³ + a·x_i + b` (so the x_i are the
roots of `x³ − m²x² + (a−2mc)x + (b−c²)`), then the elimination consistency
condition `(a − e₂)² = 4·e₁·(e₃ + b)` holds. -/
theorem vieta_elim_forward (a b m c x₁ x₂ x₃ : K)
    (h1 : x₁ + x₂ + x₃ = m ^ 2)
    (h2 : x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = a - 2 * m * c)
    (h3 : x₁ * x₂ * x₃ = c ^ 2 - b) :
    (a - (x₁ * x₂ + x₁ * x₃ + x₂ * x₃)) ^ 2
      = 4 * (x₁ + x₂ + x₃) * (x₁ * x₂ * x₃ + b) := by
  rw [h1, h2, h3]
  ring

/-- **Vieta elimination, converse.** Over an algebraically closed field with
`(2:K) ≠ 0`, the consistency condition exhibits line parameters `m, c` with
`e₁ = m²`, `e₂ = a − 2mc`, `e₃ + b = c²`. (In characteristic 2 the middle
relation degenerates to `e₂ = a` and the statement must be modified; the
study's curve is over `F₁₇`.) -/
theorem vieta_elim_converse [IsAlgClosed K] (h2 : (2 : K) ≠ 0) (a b x₁ x₂ x₃ : K)
    (h : (a - (x₁ * x₂ + x₁ * x₃ + x₂ * x₃)) ^ 2
      = 4 * (x₁ + x₂ + x₃) * (x₁ * x₂ * x₃ + b)) :
    ∃ m c : K,
      m ^ 2 = x₁ + x₂ + x₃
      ∧ a - 2 * m * c = x₁ * x₂ + x₁ * x₃ + x₂ * x₃
      ∧ c ^ 2 = x₁ * x₂ * x₃ + b := by
  obtain ⟨m, hm⟩ := IsAlgClosed.exists_pow_nat_eq (x₁ + x₂ + x₃) (by decide : 0 < 2)
  by_cases hm0 : m = 0
  · -- m = 0 forces e₁ = 0, hence (a−e₂)² = 0 and a = e₂; c² = e₃+b exists.
    subst hm0
    have he1 : x₁ + x₂ + x₃ = 0 := by simpa using hm.symm
    have hae : a - (x₁ * x₂ + x₁ * x₃ + x₂ * x₃) = 0 :=
      (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp (by simpa [he1] using h)
    obtain ⟨c, hc⟩ :=
      IsAlgClosed.exists_pow_nat_eq (x₁ * x₂ * x₃ + b) (by decide : 0 < 2)
    exact ⟨0, c, by simp [he1], by linear_combination hae, hc⟩
  · -- m ≠ 0: c := (a−e₂)/(2m); then c² = (a−e₂)²/(4e₁) = e₃+b by `h`.
    have he1' : x₁ + x₂ + x₃ ≠ 0 := by
      intro hz
      rw [hz] at hm
      exact hm0 ((pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hm)
    refine ⟨m, (a - (x₁ * x₂ + x₁ * x₃ + x₂ * x₃)) / (2 * m), hm, ?_, ?_⟩
    · field_simp
      ring
    · have h2m : (2 : K) * m ≠ 0 := mul_ne_zero (by simpa using h2) hm0
      rw [div_pow]
      have h2m2 : (2 * m) ^ 2 ≠ 0 := pow_ne_zero 2 h2m
      rw [div_eq_iff h2m2]
      -- goal: (a−e₂)² = (e₃+b)·(2m)² = (e₃+b)·4·e₁ = h
      have hsq : (2 * m) ^ 2 = 4 * m ^ 2 := by ring
      rw [hsq, hm]
      linear_combination h

/-- **The central identity, existential-sign form.** Over an algebraically
closed field with `x₁ ≠ x₂`: `f_red(x₁,x₂,x₃) = 0` iff there exist lifts
`y₁² = x₁³+ax₁+b`, `y₂² = x₂³+ax₂+b` such that the cleared chord relation
holds for one of the two sign choices — i.e. `x₃ = x(P₁+P₂)` or
`x₃ = x(P₁−P₂)`, equivalently some sign choice is collinear and
`P₁+P₂+P₃ = O` for `P₃ = −(P₁+P₂)` (its y-sign is then forced, so the
x-only condition detects realizability exactly). The diagonal `x₁ = x₂` is
excluded: there the quadratic in x₃ degenerates and the tangent case
`S3_eq_zero_of_tangent` applies. -/
theorem fRedSymm_eq_zero_iff_exists_collinear [IsAlgClosed K] (a b x₁ x₂ x₃ : K)
    (hx : x₁ ≠ x₂) :
    fRedSymm a b x₁ x₂ x₃ = 0 ↔
      ∃ y₁ y₂ : K,
        y₁ ^ 2 = x₁ ^ 3 + a * x₁ + b ∧ y₂ ^ 2 = x₂ ^ 3 + a * x₂ + b ∧
          ((x₁ - x₂) ^ 2 * (x₁ + x₂ + x₃) = (y₂ - y₁) ^ 2 ∨
           (x₁ - x₂) ^ 2 * (x₁ + x₂ + x₃) = (y₂ + y₁) ^ 2) := by
  rw [fRedSymm_eq_S3]
  obtain ⟨y₁, hy₁⟩ :=
    IsAlgClosed.exists_pow_nat_eq (x₁ ^ 3 + a * x₁ + b) (by decide : 0 < 2)
  obtain ⟨y₂, hy₂⟩ :=
    IsAlgClosed.exists_pow_nat_eq (x₂ ^ 3 + a * x₂ + b) (by decide : 0 < 2)
  have hiff := S3_eq_zero_iff a b x₁ y₁ x₂ y₂ x₃ hy₁ hy₂ hx
  constructor
  · intro hS
    exact ⟨y₁, y₂, hy₁, hy₂, hiff.mp hS⟩
  · rintro ⟨z₁, z₂, hz₁, hz₂, hz⟩
    exact (S3_eq_zero_iff a b x₁ z₁ x₂ z₂ x₃ hz₁ hz₂ hx).mpr hz

end CryptoLean.Semaev
