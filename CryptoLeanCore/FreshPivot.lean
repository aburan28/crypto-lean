import Init

/-!
# Fresh-pivot cancellation for point-label rows

This checks the finite triangular implication used in the fixed-genus
point-label screen. Rows are ordered newest first. Each row has a nonzero
entry in its pivot column, and every older row has zero in that column.
Consequently no nonzero combination of these rows can vanish in every
point column when the coefficient operations obey the listed laws. The
geometric claim that sampled divisor rows meet this fresh-pivot hypothesis
and the general rank budget when some rows lack fresh pivots are not
proved here.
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

namespace Generic

/-- Only the laws used by the fresh-pivot argument are assumed. A field
supplies them, but this `Init`-only module does not instantiate a field. -/
structure PivotLaws (K : Type) [Zero K] [Add K] [Mul K] : Prop where
  add_zero : ∀ a : K, a + 0 = a
  zero_add : ∀ a : K, 0 + a = a
  mul_zero : ∀ a : K, a * 0 = 0
  zero_mul : ∀ a : K, 0 * a = 0
  left_eq_zero_of_mul_eq_zero : ∀ a b : K, a * b = 0 → b ≠ 0 → a = 0

structure Row (K : Type) where
  coefficient : K
  pointCoefficient : Nat → K
  pivot : Nat

variable {K : Type} [Zero K] [Add K] [Mul K]

def columnSum : List (Row K) → Nat → K
  | [], _ => 0
  | row :: older, point =>
      row.coefficient * row.pointCoefficient point + columnSum older point

def HasFreshPivots : List (Row K) → Prop
  | [] => True
  | row :: older =>
      row.pointCoefficient row.pivot ≠ 0 ∧
      (∀ previous ∈ older, previous.pointCoefficient row.pivot = 0) ∧
      HasFreshPivots older

private theorem columnSum_zero_of_column_zero (laws : PivotLaws K)
    (rows : List (Row K)) (point : Nat)
    (h : ∀ row ∈ rows, row.pointCoefficient point = 0) :
    columnSum rows point = 0 := by
  induction rows with
  | nil => rfl
  | cons row older ih =>
    have hrow : row.pointCoefficient point = 0 := h row (by simp)
    have holder : ∀ previous ∈ older, previous.pointCoefficient point = 0 := by
      intro previous hp
      exact h previous (by simp [hp])
    rw [columnSum, hrow, laws.mul_zero, ih holder, laws.zero_add]

/-- The `c=0` row-cancellation implication over any coefficient system
with no zero divisors in the required orientation. -/
theorem zero_combination_has_zero_weights (laws : PivotLaws K)
    (rows : List (Row K))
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
      columnSum_zero_of_column_zero laws older row.pivot hold
    have hproduct : row.coefficient * row.pointCoefficient row.pivot = 0 := by
      have hs := hzero row.pivot
      rw [columnSum, htailPivot, laws.add_zero] at hs
      exact hs
    have hcoeff : row.coefficient = 0 :=
      laws.left_eq_zero_of_mul_eq_zero
        row.coefficient (row.pointCoefficient row.pivot) hproduct hpivot
    have holderZero : ∀ point, columnSum older point = 0 := by
      intro point
      have hs := hzero point
      rw [columnSum, hcoeff, laws.zero_mul, laws.zero_add] at hs
      exact hs
    have hih := ih htail holderZero
    intro selected hmem
    simp only [List.mem_cons] at hmem
    rcases hmem with heq | hmem
    · simpa [heq] using hcoeff
    · exact hih selected hmem

#print axioms zero_combination_has_zero_weights

/-- A marked row either contributes a fresh pivot or is counted as closed. -/
structure MarkedRow (K : Type) where
  row : Row K
  closed : Bool

def markedColumnSum : List (MarkedRow K) → Nat → K
  | [], _ => 0
  | marked :: older, point =>
      marked.row.coefficient * marked.row.pointCoefficient point +
        markedColumnSum older point

def HasFreshOpenPivots : List (MarkedRow K) → Prop
  | [] => True
  | marked :: older =>
      (marked.closed = true ∨
        (marked.row.pointCoefficient marked.row.pivot ≠ 0 ∧
          ∀ previous ∈ older,
            previous.row.pointCoefficient marked.row.pivot = 0)) ∧
      HasFreshOpenPivots older

private theorem markedColumnSum_zero_of_column_zero (laws : PivotLaws K)
    (rows : List (MarkedRow K)) (point : Nat)
    (h : ∀ marked ∈ rows, marked.row.pointCoefficient point = 0) :
    markedColumnSum rows point = 0 := by
  induction rows with
  | nil => rfl
  | cons marked older ih =>
    have hrow : marked.row.pointCoefficient point = 0 :=
      h marked (by simp)
    have holder : ∀ previous ∈ older,
        previous.row.pointCoefficient point = 0 := by
      intro previous hp
      exact h previous (by simp [hp])
    rw [markedColumnSum, hrow, laws.mul_zero, ih holder, laws.zero_add]

/-- Kernel projection onto closed-row weights is injective: if those
weights vanish, an all-column-zero combination has every weight zero. -/
theorem zero_combination_determined_by_closed_weights (laws : PivotLaws K)
    (rows : List (MarkedRow K))
    (hfresh : HasFreshOpenPivots rows)
    (hzero : ∀ point, markedColumnSum rows point = 0)
    (hclosed : ∀ marked ∈ rows,
      marked.closed = true → marked.row.coefficient = 0) :
    ∀ marked ∈ rows, marked.row.coefficient = 0 := by
  induction rows with
  | nil =>
    intro marked hmem
    simp at hmem
  | cons marked older ih =>
    have hcoeff : marked.row.coefficient = 0 := by
      rcases hfresh.1 with hc | ⟨hpivot, hold⟩
      · exact hclosed marked (by simp) hc
      · have htailPivot : markedColumnSum older marked.row.pivot = 0 :=
          markedColumnSum_zero_of_column_zero laws older marked.row.pivot hold
        have hproduct : marked.row.coefficient *
            marked.row.pointCoefficient marked.row.pivot = 0 := by
          have hs := hzero marked.row.pivot
          rw [markedColumnSum, htailPivot, laws.add_zero] at hs
          exact hs
        exact laws.left_eq_zero_of_mul_eq_zero
          marked.row.coefficient (marked.row.pointCoefficient marked.row.pivot)
          hproduct hpivot
    have holderZero : ∀ point, markedColumnSum older point = 0 := by
      intro point
      have hs := hzero point
      rw [markedColumnSum, hcoeff, laws.zero_mul, laws.zero_add] at hs
      exact hs
    have holderClosed : ∀ previous ∈ older,
        previous.closed = true → previous.row.coefficient = 0 := by
      intro previous hp hc
      exact hclosed previous (by simp [hp]) hc
    have hih := ih hfresh.2 holderZero holderClosed
    intro selected hmem
    simp only [List.mem_cons] at hmem
    rcases hmem with heq | hmem
    · simpa [heq] using hcoeff
    · exact hih selected hmem

#print axioms zero_combination_determined_by_closed_weights

end Generic

end CryptoLean.FreshPivot
