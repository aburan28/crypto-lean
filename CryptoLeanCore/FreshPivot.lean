import Init

/-!
# Fresh-pivot cancellation for integer point-label rows

This checks the finite triangular implication used in the fixed-genus
point-label screen. Rows are ordered newest first. Each row has a nonzero
entry in its pivot column, and every older row has zero in that column.
Consequently no nonzero integer combination of these rows can vanish in
every point column. The geometric claim that sampled divisor rows meet
this fresh-pivot hypothesis, and the analogous rank statement over a
prime-order coefficient field, are not proved here.
-/

set_option autoImplicit false

namespace CryptoLean.FreshPivot

structure Row where
  coefficient : Int
  pointCoefficient : Nat → Int
  pivot : Nat

/-- The coefficient of one point label in the sum of selected rows. -/
def columnSum : List Row → Nat → Int
  | [], _ => 0
  | row :: older, point =>
      row.coefficient * row.pointCoefficient point + columnSum older point

/-- Each row has a nonzero pivot absent from every older row. -/
def HasFreshPivots : List Row → Prop
  | [] => True
  | row :: older =>
      row.pointCoefficient row.pivot ≠ 0 ∧
      (∀ previous ∈ older, previous.pointCoefficient row.pivot = 0) ∧
      HasFreshPivots older

private theorem columnSum_zero_of_column_zero (rows : List Row) (point : Nat)
    (h : ∀ row ∈ rows, row.pointCoefficient point = 0) :
    columnSum rows point = 0 := by
  induction rows with
  | nil => rfl
  | cons row older ih =>
    have hrow : row.pointCoefficient point = 0 := h row (by simp)
    have holder : ∀ previous ∈ older, previous.pointCoefficient point = 0 := by
      intro previous hp
      exact h previous (by simp [hp])
    simp [columnSum, hrow, ih holder]

/-- A zero point-label combination of fresh-pivot rows has zero weight
on every row. This is a statement about the displayed point columns only. -/
theorem zero_combination_has_zero_weights (rows : List Row)
    (hfresh : HasFreshPivots rows)
    (hzero : ∀ point, columnSum rows point = 0) :
    ∀ row ∈ rows, row.coefficient = 0 := by
  induction rows with
  | nil =>
    intro row hmem
    simp at hmem
  | cons row older ih =>
    have hpivot : row.pointCoefficient row.pivot ≠ 0 := hfresh.1
    have hold : ∀ previous ∈ older,
        previous.pointCoefficient row.pivot = 0 := hfresh.2.1
    have htail : HasFreshPivots older := hfresh.2.2
    have htailPivot : columnSum older row.pivot = 0 :=
      columnSum_zero_of_column_zero older row.pivot hold
    have hproduct : row.coefficient * row.pointCoefficient row.pivot = 0 := by
      have hs := hzero row.pivot
      simp [columnSum, htailPivot] at hs
      exact hs
    have hcoeff : row.coefficient = 0 := by
      rcases Int.mul_eq_zero.mp hproduct with hc | hp
      · exact hc
      · exact False.elim (hpivot hp)
    have holderZero : ∀ point, columnSum older point = 0 := by
      intro point
      have hs := hzero point
      simp [columnSum, hcoeff] at hs
      exact hs
    have hih := ih htail holderZero
    intro selected hmem
    simp only [List.mem_cons] at hmem
    rcases hmem with heq | hmem
    · simpa [heq] using hcoeff
    · exact hih selected hmem

#print axioms zero_combination_has_zero_weights

end CryptoLean.FreshPivot
