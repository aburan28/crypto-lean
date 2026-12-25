import Init

/-!
# Arithmetic bound for weighted zero-word interpolation

Each list entry stores an interpolation multiplicity and a Boolean recording
whether the point lies in a proposed section's zero support. The geometric
line-bundle argument in the consumer research note would supply the
`j * m + excess j xs ≤ D` hypothesis for a nonzero coefficient of an
interpolation polynomial. This module proves only the finite arithmetic
implication; it does not formalize that geometric premise or a DLP bound.
-/

set_option autoImplicit false

namespace CryptoLean.WeightedZeroWord

def score : List (Nat × Bool) → Nat
  | [] => 0
  | (s, b) :: xs => (if b then s else 0) + score xs

def selectedCount : List (Nat × Bool) → Nat
  | [] => 0
  | (_, b) :: xs => (if b then 1 else 0) + selectedCount xs

def excess (j : Nat) : List (Nat × Bool) → Nat
  | [] => 0
  | (s, _) :: xs => (s - j) + excess j xs

/-- The interpolation score is bounded by a fixed coefficient index times
the support size plus the total excess multiplicity above that index. -/
theorem score_le_count_excess (xs : List (Nat × Bool)) (j : Nat) :
    score xs ≤ j * selectedCount xs + excess j xs := by
  induction xs with
  | nil => simp [score, selectedCount, excess]
  | cons head tail ih =>
    rcases head with ⟨s, b⟩
    cases b with
    | false =>
      simp [score, selectedCount, excess] at *
      omega
    | true =>
      simp [score, selectedCount, excess, Nat.mul_add] at *
      omega

/-- If a coefficient's degree bound holds and at most `m` indices are
selected, the weighted interpolation score cannot exceed `D`. -/
theorem score_le_degree (xs : List (Nat × Bool)) (j m D : Nat)
    (hcount : selectedCount xs ≤ m)
    (hdegree : j * m + excess j xs ≤ D) : score xs ≤ D := by
  have haux := score_le_count_excess xs j
  have hmul := Nat.mul_le_mul_left j hcount
  omega

/-- The strict score inequality required by the usual zero-count
root-forcing step is incompatible with any coefficient degree bound. -/
theorem no_strict_score (xs : List (Nat × Bool)) (m D : Nat)
    (hcount : selectedCount xs ≤ m)
    (hcoeff : ∃ j, j * m + excess j xs ≤ D) :
    ¬ D < score xs := by
  obtain ⟨j, hj⟩ := hcoeff
  have hle := score_le_degree xs j m D hcount hj
  omega

#print axioms score_le_count_excess
#print axioms score_le_degree
#print axioms no_strict_score

end CryptoLean.WeightedZeroWord
