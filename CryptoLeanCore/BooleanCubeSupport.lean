import Init

/-!
# Support of bounded-degree Boolean polynomials

This module isolates the finite combinatorial step in the prime-field
signed-panel argument. A polynomial is represented by its recursive
multilinear expansion in Boolean variables. The geometric identification of
a determinant with such a polynomial is not part of this module.
-/

set_option autoImplicit false

namespace CryptoLean.BooleanCubeSupport

inductive Poly (R : Type) : Nat → Nat → Type where
  | atom (a : R) (h : Nat) : Poly R 0 h
  | copy {n : Nat} (a : Poly R n 0) : Poly R (n + 1) 0
  | split {n h : Nat} (a : Poly R n (h + 1)) (c : Poly R n h) :
      Poly R (n + 1) (h + 1)

def values {R : Type} [Add R] {n h : Nat} : Poly R n h → List R
  | .atom a _ => [a]
  | .copy a => values a ++ values a
  | .split a c => values a ++ List.zipWith (· + ·) (values a) (values c)

def support {R : Type} [Zero R] [DecidableEq R] : List R → Nat
  | [] => 0
  | x :: xs => (if x ≠ 0 then 1 else 0) + support xs

theorem values_length {R : Type} [Add R] {n h : Nat} (f : Poly R n h) :
    (values f).length = 2 ^ n := by
  induction f with
  | atom a h => simp [values]
  | copy a ih =>
    simp only [values, List.length_append, ih, Nat.pow_succ]
    omega
  | split a c iha ihc =>
    simp only [values, List.length_append, List.length_zipWith,
      iha, ihc, Nat.min_self, Nat.pow_succ]
    omega

private theorem pair_support {R : Type} [Add R] [Zero R] [DecidableEq R]
    (hzero : ∀ c : R, 0 + c = c) (a c : R) :
    (if a ≠ 0 then 1 else 0) +
      (if a + c ≠ 0 then 1 else 0) ≥
      (if c ≠ 0 then 1 else 0) := by
  by_cases hc : c = 0
  · simp [hc]
  · by_cases ha : a = 0
    · simp [ha, hc, hzero]
    · simp only [ne_eq, ha, hc, not_false_eq_true, ↓reduceIte]
      omega

private theorem support_add_lower {R : Type} [Add R] [Zero R] [DecidableEq R]
    (hzero : ∀ c : R, 0 + c = c)
    (as cs : List R) (hlen : as.length = cs.length) :
    support as + support (List.zipWith (· + ·) as cs) ≥ support cs := by
  induction as generalizing cs with
  | nil =>
    cases cs with
    | nil => simp [support]
    | cons c cs => simp at hlen
  | cons a as ih =>
    cases cs with
    | nil => simp at hlen
    | cons c cs =>
      have ht : as.length = cs.length := by simpa using hlen
      have hi := ih cs ht
      have hp := pair_support hzero a c
      simp only [support, List.zipWith_cons_cons] at *
      omega

private theorem support_append {R : Type} [Zero R] [DecidableEq R]
    (as bs : List R) : support (as ++ bs) = support as + support bs := by
  induction as with
  | nil => simp [support]
  | cons a as ih => simp [support, ih, Nat.add_assoc]

private theorem zero_of_support_zero {R : Type} [Zero R] [DecidableEq R]
    (cs : List R) (hz : support cs = 0) : ∀ c ∈ cs, c = 0 := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [support] at hz
    have hc : c = 0 := by
      by_cases hcz : c = 0
      · exact hcz
      · simp [hcz] at hz
    have ht : support cs = 0 := by simpa [hc] using hz
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hc
    · exact ih ht x hx

private theorem zip_add_zero {R : Type} [Add R] [Zero R] [DecidableEq R]
    (hright : ∀ a : R, a + 0 = a) (as cs : List R)
    (hz : support cs = 0) :
    List.zipWith (· + ·) as cs = as.take cs.length := by
  induction as generalizing cs with
  | nil => simp
  | cons a as ih =>
    cases cs with
    | nil => simp
    | cons c cs =>
      have hcz := zero_of_support_zero (c :: cs) hz c (by simp)
      have htail : support cs = 0 := by simpa [support, hcz] using hz
      simp [List.zipWith_cons_cons, hcz, hright, ih cs htail]

/-- A nonzero bounded-degree Boolean multilinear polynomial is nonzero on
at least a `2^(-h)` fraction of the Boolean cube. The inequality avoids
division and also covers degree budgets larger than the number of variables. -/
theorem support_bound {R : Type} [Add R] [Zero R] [DecidableEq R]
    (hleft : ∀ c : R, 0 + c = c)
    (hright : ∀ a : R, a + 0 = a)
    {n h : Nat} (f : Poly R n h)
    (hnz : 0 < support (values f)) :
    2 ^ n ≤ 2 ^ h * support (values f) := by
  induction f with
  | atom a h =>
    have ha : a ≠ 0 := by
      by_cases hz : a = 0
      · simp [values, support, hz] at hnz
      · exact hz
    simpa [values, support, ha] using
      (Nat.one_le_pow h 2 (by decide))
  | copy a ih =>
    rename_i nn
    simp only [values, support_append] at hnz ⊢
    have hpos : 0 < support (values a) := by omega
    have hb : 2 ^ nn ≤ support (values a) := by
      simpa [Nat.pow_zero] using ih hpos
    calc
      2 ^ (nn + 1) = 2 * 2 ^ nn := by simp [Nat.pow_succ, Nat.mul_comm]
      _ ≤ 2 * support (values a) := Nat.mul_le_mul_left 2 hb
      _ = 2 ^ 0 * (support (values a) + support (values a)) := by
        simp only [Nat.pow_zero, Nat.one_mul]
        omega
  | split a c iha ihc =>
    rename_i nn hh
    have hlen : (values a).length = (values c).length := by
      rw [values_length, values_length]
    have hpair := support_add_lower hleft (values a) (values c) hlen
    simp only [values, support_append] at hnz ⊢
    by_cases hcz : support (values c) = 0
    · have hzip := zip_add_zero hright (values a) (values c) hcz
      rw [hlen.symm, List.take_length] at hzip
      rw [hzip] at hnz ⊢
      have ha : 0 < support (values a) := by omega
      have hb := iha ha
      calc
        2 ^ (nn + 1) = 2 * 2 ^ nn := by
          simp [Nat.pow_succ, Nat.mul_comm]
        _ ≤ 2 * (2 ^ (hh + 1) * support (values a)) :=
          Nat.mul_le_mul_left 2 hb
        _ = 2 ^ (hh + 1) *
            (support (values a) + support (values a)) := by
          simp only [Nat.mul_add]
          omega
    · have hc : 0 < support (values c) := by omega
      have hb := ihc hc
      have hmul := Nat.mul_le_mul_left 2 hpair
      calc
        2 ^ (_ + 1) = 2 * 2 ^ _ := by simp [Nat.pow_succ, Nat.mul_comm]
        _ ≤ 2 * (2 ^ _ * support (values c)) := Nat.mul_le_mul_left 2 hb
        _ ≤ 2 * (2 ^ _ * (support (values a) +
            support (List.zipWith (· + ·) (values a) (values c)))) := by
              apply Nat.mul_le_mul_left
              exact Nat.mul_le_mul_left _ hpair
        _ = 2 ^ (_ + 1) * (support (values a) +
            support (List.zipWith (· + ·) (values a) (values c))) := by
              simp [Nat.pow_succ, Nat.mul_comm, Nat.mul_assoc]

#print axioms support_bound

end CryptoLean.BooleanCubeSupport
