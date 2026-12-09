import Mathlib

/-!
# The arity/oracle-order threshold for prime-field index calculus

**Source.** `crypto:research/notes/ecdlp-general/RESEARCH_ALGEBRAIC_IC_LOWER_BOUND.md`
(2026-10-31; theorem draft, lead L1 of `RESEARCH_PRIME_FIELD_LEADS_20261031.md`),
§4 Theorem 2 + its consequence and §5 "The quantitative bar on the solving-degree
slope". Lean target `TASK-20261024-9fbb0f` of `RQ-ECDLP-361f3a` (crypto-autoresearcher
ledger): the threshold "fixes exactly which oracle cost exponent an arity-m
prime-field index calculus needs to beat 1/2, so that every future oracle proposal
is decided by one measured exponent instead of a new campaign".

## What this module formalises

* the **binary entropy** `H₂(x) = −x·log₂(x) − (1−x)·log₂(1−x)` on `[0,1]`, with
  its endpoint values, its global continuity, its nonnegativity, and its strict
  monotonicity on `[0, 1/2]` (derivative `H₂′(x) = log₂((1−x)/x) > 0` on the
  interior, via `strictMonoOn_of_deriv_pos`);
* the **threshold function** of §5, for arity `m ≥ 2` and tower degree `d ≥ 2`:

      F_{m,d}(α) = (m + α) · H₂(α / (m + α)) − ((m − 1)/2) · log₂ d,

  whose least root `α*(m,d)` is "the quantitative bar on the solving-degree
  slope". The source's identification (its §5 threshold equation): under the
  model, the 1/2-exponent bar `c ≥ (m−1)/2` is exactly `F_{m,d}(α) ≥ 0`, which
  holds exactly when `α ≥ α*(m,d)` — formalised below as the criterion
  equivalence on `[0, m]`, the "one measured exponent" the RQ asks for. The §5
  table (`α*` for `m = 3..8`, `d ∈ {2,3,4}`) is the numerical artifact of the
  defining equation; the equation's solution structure is what is formalised
  here;
* **existence and uniqueness of `α*`** on `[0, m]`: `F` is continuous on `[0, m]`
  (a composition/product of continuous functions — `H₂` is globally continuous
  because `x ↦ x·log x` is), `F(0) < 0`, `F(m) > 0` for the table's degrees
  (exact for `d ∈ {2,4}`; `d = 3` via `log₂ 3 < 2`, i.e. `ln 3 < ln 4 = 2·ln 2`),
  `F` strictly increasing on `[0, m]` (a product of two strictly increasing
  nonnegative factors minus a constant — elementary); and the intermediate value
  theorem gives the root.

## Modelling choices (stated honestly)

* The source note labels Theorem 1/2 "PROVED given H_C, H_E, H_T" — the model
  hypotheses are part of the theorem's structure. This module formalises the
  self-contained entropy/threshold analysis (exact real analysis, no rounding);
  the asymptotic cost bounds `E[T] ≥ r^{c/(m−1) − o(1)}` etc. and the model's
  `c(α, m, d, ρ)` formula remain consumer obligations (the note's own
  "reduced, not proved" label for `m ≥ 3`).
* `H₂` at the endpoints uses Mathlib's `Real.log 0 = 0` convention; the global
  continuity of `x ↦ x·log x` (`Real.continuous_mul_log`) makes `H₂` continuous
  on all of `ℝ`, so the IVT runs on the closed interval `[0, m]` with no separate
  endpoint-limit argument.
-/

open Real Set Filter

noncomputable section

namespace CryptoLean

-- ═══════════════════════════════════════════════════════════════════════════
-- Part 1: the binary entropy
-- ═══════════════════════════════════════════════════════════════════════════

/-- The binary (Shannon) entropy `H₂(x) = −x·log₂(x) − (1−x)·log₂(1−x)`,
defined on all of `ℝ` (the source note uses it on `[0,1]`). -/
def binEntropy (x : ℝ) : ℝ :=
  -x * log x / log 2 - (1 - x) * log (1 - x) / log 2

lemma log2_pos : 0 < log 2 := log_pos (by norm_num)

lemma log2_ne_zero : log 2 ≠ 0 := ne_of_gt log2_pos

@[simp] lemma binEntropy_zero : binEntropy 0 = 0 := by
  simp [binEntropy]

@[simp] lemma binEntropy_one : binEntropy 1 = 0 := by
  simp [binEntropy]

lemma binEntropy_half : binEntropy (1 / 2 : ℝ) = 1 := by
  have h1 : log (1 / 2 : ℝ) = -log 2 := by
    rw [log_div (by norm_num) (by norm_num), log_one, zero_sub]
  have h2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  simp only [binEntropy, h1, h2]
  field_simp [log2_ne_zero]
  ring

/-- `H₂` is continuous on all of `ℝ`: both summands are `(· * log ·)` composed
with an affine map, divided by the constant `log 2`. -/
lemma binEntropy_continuous : Continuous binEntropy := by
  have h1 : Continuous (fun x => -(x * log x) / log 2) :=
    (continuous_mul_log.neg).div_const (log 2)
  have h2 : Continuous (fun x => (1 - x) * log (1 - x) / log 2) :=
    (continuous_mul_log.comp (continuous_const.sub continuous_id)).div_const (log 2)
  have heq : binEntropy = fun x => -(x * log x) / log 2 - (1 - x) * log (1 - x) / log 2 := by
    funext x
    simp only [binEntropy]
    ring
  rw [heq]
  exact h1.sub h2

/-- The derivative `H₂′(x) = log₂((1−x)/x)` on `(0,1)`. -/
lemma binEntropy_hasDerivAt (x : ℝ) (hx : x ∈ Ioo 0 1) :
    HasDerivAt binEntropy (log ((1 - x) / x) / log 2) x := by
  have hx0 : x ≠ 0 := ne_of_gt hx.1
  have hx1 : (1 - x) ≠ 0 := by linarith [hx.2]
  -- d/dx [x * log x] = log x + 1
  have hmul : HasDerivAt (fun y => y * log y) (log x + 1) x := hasDerivAt_mul_log hx0
  -- term 1: -(x * log x) / log 2, derivative -(log x + 1) / log 2
  have t1 : HasDerivAt (fun y => -(y * log y) / log 2) (-(log x + 1) / log 2) x :=
    hmul.neg.div_const (log 2)
  -- d/dx [log (1 - y)] = -1 / (1 - x)
  have hdx : HasDerivAt (fun y => (1 : ℝ) - y) (-1) x :=
    (hasDerivAt_id' (x := x)).const_sub (1 : ℝ)
  have hcomp : HasDerivAt (fun y => log (1 - y)) (-1 / (1 - x)) x := hdx.log hx1
  -- d/dx [(1-y) * log (1-y)] = -(log (1-x) + 1), by the product rule
  have hmul2 : HasDerivAt (fun y => (1 - y) * log (1 - y)) (-(log (1 - x) + 1)) x := by
    refine (hdx.mul hcomp).congr_deriv ?_
    field_simp
    ring
  -- term 2: -((1-y) * log (1-y)) / log 2, derivative (log (1-x) + 1) / log 2
  have t2 : HasDerivAt (fun y => -((1 - y) * log (1 - y)) / log 2) ((log (1 - x) + 1) / log 2) x :=
    (hmul2.neg.div_const (log 2)).congr_deriv (by ring)
  -- sum
  have hsum : HasDerivAt (fun y => -(y * log y) / log 2 + -((1 - y) * log (1 - y)) / log 2)
      (-(log x + 1) / log 2 + (log (1 - x) + 1) / log 2) x := t1.add t2
  have heq : binEntropy = fun y => -(y * log y) / log 2 + -((1 - y) * log (1 - y)) / log 2 := by
    funext y
    simp only [binEntropy]
    ring
  have htarget : -(log x + 1) / log 2 + (log (1 - x) + 1) / log 2 = log ((1 - x) / x) / log 2 := by
    field_simp [log2_ne_zero]
    rw [log_div (by linarith [hx.2]) hx0]
    ring
  rw [heq]
  exact hsum.congr_deriv htarget

lemma binEntropy_deriv_pos (x : ℝ) (hx : x ∈ Ioo 0 (1 / 2)) : 0 < deriv binEntropy x := by
  have hd := (binEntropy_hasDerivAt x ⟨hx.1, by linarith [hx.2]⟩).deriv
  rw [hd]
  refine div_pos (log_pos ?_) log2_pos
  rw [one_lt_div hx.1]
  linarith [hx.2]

/-- `H₂` is nonnegative on `[0,1]`: each summand `−t·log₂(t)` with `t ∈ [0,1]`
is nonnegative (since `log t ≤ 0`). -/
lemma binEntropy_nonneg (x : ℝ) (hx : x ∈ Icc 0 1) : 0 ≤ binEntropy x := by
  have hl2 : 0 ≤ log 2 := le_of_lt log2_pos
  have h1 : 0 ≤ -x * log x / log 2 := by
    refine div_nonneg ?_ hl2
    have hprod : x * log x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hx.1 (log_nonpos hx.1 hx.2)
    have : -x * log x = -(x * log x) := by ring
    rw [this]
    linarith
  have h2 : 0 ≤ -(1 - x) * log (1 - x) / log 2 := by
    refine div_nonneg ?_ hl2
    have hprod : (1 - x) * log (1 - x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith [hx.2])
        (log_nonpos (by linarith [hx.2]) (by linarith [hx.1]))
    have : -(1 - x) * log (1 - x) = -((1 - x) * log (1 - x)) := by ring
    rw [this]
    linarith
  have heq : binEntropy x = -x * log x / log 2 + (-(1 - x) * log (1 - x) / log 2) := by
    simp only [binEntropy]
    ring
  rw [heq]
  linarith

/-- `H₂` is strictly increasing on `[0, 1/2]`: continuous on the convex set,
derivative `log₂((1−x)/x) > 0` on the interior `(0, 1/2)`. -/
lemma binEntropy_strictMonoOn_half : StrictMonoOn binEntropy (Icc 0 (1 / 2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2)) binEntropy_continuous.continuousOn
  intro x hx
  have hx' : x ∈ Ioo 0 (1 / 2) := by
    rw [interior_Icc] at hx
    exact hx
  have hd : deriv binEntropy x = log ((1 - x) / x) / log 2 :=
    (binEntropy_hasDerivAt x ⟨hx'.1, by linarith [hx'.2]⟩).deriv
  rw [hd]
  refine div_pos (log_pos ?_) log2_pos
  rw [one_lt_div hx'.1]
  linarith [hx'.2]

-- ═══════════════════════════════════════════════════════════════════════════
-- Part 2: the threshold function
-- ═══════════════════════════════════════════════════════════════════════════

/-- The §5 threshold function `F_{m,d}(α) = (m + α)·H₂(α/(m+α)) − ((m−1)/2)·log₂ d`.
Its least root on `[0, m]` (when positive at `m`) is the solving-degree slope
bar `α*(m,d)`: a tower family with slope `α` clears the 1/2-exponent bar iff
`α ≥ α*`. -/
def thresholdF (m d : ℕ) (α : ℝ) : ℝ :=
  ((m : ℝ) + α) * binEntropy (α / ((m : ℝ) + α)) - (((m : ℝ) - 1) / 2) * log (d : ℝ) / log 2

lemma thresholdF_zero (m d : ℕ) :
    thresholdF m d 0 = -((((m : ℝ) - 1) / 2) * log (d : ℝ) / log 2) := by
  simp [thresholdF, binEntropy_zero]

lemma thresholdF_zero_neg (m d : ℕ) (hm : 2 ≤ m) (hd : 2 ≤ d) : thresholdF m d 0 < 0 := by
  rw [thresholdF_zero]
  have hlogd : 0 < log (d : ℝ) := log_pos (by exact_mod_cast (by linarith))
  have hhalf : 0 < ((m : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hpos : 0 < (((m : ℝ) - 1) / 2) * log (d : ℝ) / log 2 :=
    div_pos (mul_pos hhalf hlogd) log2_pos
  linarith

/-- `g(α) = α/(m+α)` is strictly increasing and lands in `[0, 1/2]` on `[0, m]`. -/
lemma thresholdF_g_mono (m : ℕ) (hm : 2 ≤ m) :
    ∀ a b, a ∈ Icc 0 (m : ℝ) → b ∈ Icc 0 (m : ℝ) → a < b →
      a / ((m : ℝ) + a) < b / ((m : ℝ) + b) ∧ b / ((m : ℝ) + b) ≤ 1 / 2 := by
  intro a b ha hb hab
  have hmR : 0 < (m : ℝ) := by exact_mod_cast (by linarith)
  have ha1 : 0 < (m : ℝ) + a := by linarith [ha.1]
  have hb1 : 0 < (m : ℝ) + b := by linarith [hb.1]
  constructor
  · rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · rw [div_le_iff₀ (by linarith)]
    nlinarith [hb.2]

/-- `F` is strictly increasing on `[0, m]`: a product of two strictly increasing
nonnegative factors minus a constant. -/
lemma thresholdF_strictMonoOn (m d : ℕ) (hm : 2 ≤ m) :
    StrictMonoOn (thresholdF m d) (Icc 0 (m : ℝ)) := by
  intro a ha b hb hab
  have hmR : 0 < (m : ℝ) := by exact_mod_cast (by linarith)
  have ha1 : 0 < (m : ℝ) + a := by linarith [ha.1]
  have hb1 : 0 < (m : ℝ) + b := by linarith [hb.1]
  obtain ⟨hg, hgle⟩ := thresholdF_g_mono m hm a b ha hb hab
  have hga : a / ((m : ℝ) + a) ∈ Icc 0 (1 / 2) :=
    ⟨div_nonneg ha.1 (by linarith), by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [ha.2]⟩
  have hgb : b / ((m : ℝ) + b) ∈ Icc 0 (1 / 2) :=
    ⟨div_nonneg hb.1 (by linarith), hgle⟩
  have hH : binEntropy (a / ((m : ℝ) + a)) < binEntropy (b / ((m : ℝ) + b)) :=
    binEntropy_strictMonoOn_half hga hgb hg
  have hHb : 0 ≤ binEntropy (b / ((m : ℝ) + b)) :=
    binEntropy_nonneg _ ⟨by linarith [hgb.1], by linarith [hgb.2]⟩
  -- F(b) - F(a) = (b-a)·H₂(g(b)) + (m+a)·(H₂(g(b)) - H₂(g(a))) > 0
  have hkey : thresholdF m d (b : ℝ) - thresholdF m d a =
      (b - a) * binEntropy (b / ((m : ℝ) + b)) + ((m : ℝ) + a) *
        (binEntropy (b / ((m : ℝ) + b)) - binEntropy (a / ((m : ℝ) + a))) := by
    simp only [thresholdF]
    ring
  have h1 : 0 ≤ (b - a) * binEntropy (b / ((m : ℝ) + b)) :=
    mul_nonneg (by linarith) hHb
  have h2 : 0 < ((m : ℝ) + a) * (binEntropy (b / ((m : ℝ) + b)) - binEntropy (a / ((m : ℝ) + a))) :=
    mul_pos ha1 (by linarith)
  linarith [hkey]

/-- At `α = m` the entropy argument is `1/2`, so `H₂ = 1`. -/
lemma thresholdF_entropy_half (m : ℕ) (hm : 2 ≤ m) :
    binEntropy ((m : ℝ) / ((m : ℝ) + (m : ℝ))) = 1 := by
  have hdiv : (m : ℝ) / ((m : ℝ) + (m : ℝ)) = 1 / 2 := by
    have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (by linarith)
    field_simp
    ring
  rw [hdiv, binEntropy_half]

/-- The value of `F_{m,d}` at `α = m`: `2m − ((m−1)/2)·log₂ d`. (Stated with `d`
a variable so the degree coercion is not folded; the table's degrees are
specialised below.) -/
lemma thresholdF_m_eq (m d : ℕ) (hm : 2 ≤ m) :
    thresholdF m d (m : ℝ) = 2 * (m : ℝ) - ((m : ℝ) - 1) / 2 * (log (d : ℝ) / log 2) := by
  have h2 := thresholdF_entropy_half m hm
  unfold thresholdF
  rw [h2]
  have hrw : ((m : ℝ) - 1) / 2 * log (d : ℝ) / log 2 =
      ((m : ℝ) - 1) / 2 * (log (d : ℝ) / log 2) := by ring
  rw [hrw]
  ring

/-- `F_{m,2}(m) = 2m − (m−1)/2 > 0` (exact: `log₂ 2 = 1`). -/
lemma thresholdF_m_pos_d2 (m : ℕ) (hm : 2 ≤ m) : thresholdF m 2 (m : ℝ) > 0 := by
  rw [thresholdF_m_eq m 2 hm]
  have hlog : log ((2 : ℕ) : ℝ) / log 2 = 1 := by
    rw [show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num]
    field_simp
  rw [hlog]
  have : (2 : ℝ) ≤ m := by exact_mod_cast hm
  linarith

/-- `F_{m,3}(m) > 0` for `2 ≤ m` (via `log₂ 3 < 2`: `ln 3 < ln 4 = 2·ln 2`). -/
lemma thresholdF_m_pos_d3 (m : ℕ) (hm : 2 ≤ m) : thresholdF m 3 (m : ℝ) > 0 := by
  rw [thresholdF_m_eq m 3 hm]
  have hlog3 : log ((3 : ℕ) : ℝ) / log 2 < 2 := by
    rw [show ((3 : ℕ) : ℝ) = (3 : ℝ) by norm_num, div_lt_iff₀ log2_pos]
    have h4 : log (4 : ℝ) = 2 * log 2 := by
      have h : (4 : ℝ) = 2 * 2 := by norm_num
      rw [h, log_mul (by norm_num) (by norm_num)]
      ring
    have hlt : log 3 < log 4 := log_lt_log (by norm_num) (by norm_num)
    rw [h4] at hlt
    exact hlt
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : 0 < ((m : ℝ) - 1) / 2 := by linarith
  have hprod : ((m : ℝ) - 1) / 2 * (log ((3 : ℕ) : ℝ) / log 2) < (m : ℝ) - 1 := by
    have h := mul_lt_mul_of_pos_left hlog3 h1
    have hB : ((m : ℝ) - 1) / 2 * 2 = (m : ℝ) - 1 := by ring
    linarith
  linarith

/-- `F_{m,4}(m) = m + 1 > 0` (exact: `log₂ 4 = 2`). -/
lemma thresholdF_m_pos_d4 (m : ℕ) (hm : 2 ≤ m) : thresholdF m 4 (m : ℝ) > 0 := by
  rw [thresholdF_m_eq m 4 hm]
  have hlog4 : log ((4 : ℕ) : ℝ) / log 2 = 2 := by
    rw [show ((4 : ℕ) : ℝ) = (4 : ℝ) by norm_num]
    have h : log (4 : ℝ) = 2 * log 2 := by
      have h4 : (4 : ℝ) = 2 * 2 := by norm_num
      rw [h4, log_mul (by norm_num) (by norm_num)]
      ring
    rw [h]
    field_simp
  rw [hlog4]
  have : (2 : ℝ) ≤ m := by exact_mod_cast hm
  linarith

/-- `F_{m,d}` is continuous on `[0, m]` (for `m ≥ 2`, so `m + α > 0` there):
a product of continuous functions composed with the globally-continuous `H₂`. -/
lemma thresholdF_continuousOn (m d : ℕ) (hm : 2 ≤ m) :
    ContinuousOn (thresholdF m d) (Icc 0 (m : ℝ)) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast (by linarith)
  have hfrac : ContinuousOn (fun α : ℝ => α / ((m : ℝ) + α)) (Icc 0 (m : ℝ)) :=
    ContinuousOn.div continuousOn_id (continuousOn_const.add continuousOn_id)
      (fun α hα => by linarith [hα.1])
  have hH : ContinuousOn (fun α => binEntropy (α / ((m : ℝ) + α))) (Icc 0 (m : ℝ)) :=
    binEntropy_continuous.continuousOn.comp hfrac (fun α _ => Set.mem_univ _)
  have hmul : ContinuousOn (fun α => ((m : ℝ) + α) * binEntropy (α / ((m : ℝ) + α))) (Icc 0 (m : ℝ)) :=
    (continuousOn_const.add continuousOn_id).mul hH
  have heq : thresholdF m d =
      fun α => ((m : ℝ) + α) * binEntropy (α / ((m : ℝ) + α)) - (((m : ℝ) - 1) / 2) * log (d : ℝ) / log 2 :=
    rfl
  rw [heq]
  exact hmul.sub continuousOn_const

-- ═══════════════════════════════════════════════════════════════════════════
-- Part 3: the root and the criterion
-- ═══════════════════════════════════════════════════════════════════════════

/-- Existence and uniqueness of the slope bar `α*` on `[0, m]`: the IVT on
`[0, m]` (where `F(0) < 0 < F(m)` and `F` is continuous) supplies a root, and
strict monotonicity makes it unique. -/
theorem threshold_root_exists_unique (m d : ℕ) (hm : 2 ≤ m) (hd : 2 ≤ d)
    (hFm : thresholdF m d (m : ℝ) > 0) :
    ∃! α, α ∈ Icc 0 (m : ℝ) ∧ thresholdF m d α = 0 := by
  have hF0 : thresholdF m d 0 < 0 := thresholdF_zero_neg m d hm hd
  have hcont : ContinuousOn (thresholdF m d) (Icc 0 (m : ℝ)) := thresholdF_continuousOn m d hm
  have hab : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by linarith)
  have h0mem : (0 : ℝ) ∈ Icc (thresholdF m d 0) (thresholdF m d (m : ℝ)) :=
    ⟨le_of_lt hF0, le_of_lt hFm⟩
  obtain ⟨α, hα, hFα⟩ := intermediate_value_Icc hab hcont h0mem
  refine ⟨α, ⟨hα, hFα⟩, fun β hβ => ?_⟩
  obtain ⟨hβmem, hFβ⟩ := hβ
  have hmono := thresholdF_strictMonoOn m d hm
  rcases lt_trichotomy α β with hlt | heq | hgt
  · have : thresholdF m d α < thresholdF m d β := hmono hα hβmem hlt
    linarith [hFα, hFβ]
  · exact heq.symm
  · have : thresholdF m d β < thresholdF m d α := hmono hβmem hα hgt
    linarith [hFα, hFβ]

/-- The criterion equivalence — the RQ's "one measured exponent": on `[0, m]`,
the 1/2-exponent bar `F ≥ 0` (the source's identification of `c ≥ (m−1)/2`)
holds exactly when the slope clears the bar `α ≥ α*`. -/
theorem threshold_criterion (m d : ℕ) (hm : 2 ≤ m) (hd : 2 ≤ d)
    (hFm : thresholdF m d (m : ℝ) > 0) :
    ∃ αstar ∈ Icc 0 (m : ℝ),
      thresholdF m d αstar = 0 ∧
      ∀ α ∈ Icc 0 (m : ℝ), thresholdF m d α ≥ 0 ↔ α ≥ αstar := by
  obtain ⟨αstar, ⟨hαstar_mem, hαstar⟩, _⟩ := threshold_root_exists_unique m d hm hd hFm
  refine ⟨αstar, hαstar_mem, hαstar, fun α hαmem => ?_⟩
  have hmono := thresholdF_strictMonoOn m d hm
  constructor
  · intro hFα
    by_cases hge : αstar ≤ α
    · exact hge
    · have hlt : α < αstar := not_le.mp hge
      have : thresholdF m d α < thresholdF m d αstar := hmono hαmem hαstar_mem hlt
      linarith [hFα, hαstar]
  · intro hge
    by_cases heq : α = αstar
    · subst heq
      linarith [hαstar]
    · have hlt : αstar < α := lt_of_le_of_ne hge (Ne.symm heq)
      have : thresholdF m d αstar < thresholdF m d α := hmono hαstar_mem hαmem hlt
      linarith [hαstar]

end CryptoLean
