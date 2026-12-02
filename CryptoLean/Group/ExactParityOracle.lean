import Mathlib.Data.Nat.Size
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring

/-!
# Exact parity-of-log oracle reduction

`sections/IMG09.md` (IMG09-L20) observes that an exact parity-of-log oracle
recovers a discrete logarithm in logarithmically many calls. This module
formalizes that deterministic claim. It does not assert the average-bias
predictor reduction proposed in EXP-HUS-FP-002(B).
-/

set_option autoImplicit false

namespace CryptoLean.Group

variable {G : Type*} [Group G] (g : G) (r : ℕ)

/-- One exact parity bit permits halving the unknown exponent in an odd-order
cyclic group. -/
private theorem parityStep_pow (hr : Odd r) (hg : g ^ r = 1)
    (k : ℕ) (_hk : k < r) :
    (g ^ k * g ^ (r - k % 2)) ^ ((r + 1) / 2) = g ^ (k / 2) := by
  obtain ⟨t, ht⟩ := hr
  have hlin : k + (r - k % 2) = 2 * (k / 2) + r := by omega
  have he : 2 * ((r + 1) / 2) = r + 1 := by omega
  calc
    (g ^ k * g ^ (r - k % 2)) ^ ((r + 1) / 2) =
        (g ^ (k + (r - k % 2))) ^ ((r + 1) / 2) := by rw [pow_add]
    _ = (g ^ (2 * (k / 2) + r)) ^ ((r + 1) / 2) := by rw [hlin]
    _ = (g ^ (2 * (k / 2))) ^ ((r + 1) / 2) := by rw [pow_add, hg, mul_one]
    _ = g ^ ((2 * (k / 2)) * ((r + 1) / 2)) := by rw [← pow_mul]
    _ = g ^ ((k / 2) * r + k / 2) := by
      congr 1
      calc
        (2 * (k / 2)) * ((r + 1) / 2) =
            (k / 2) * (2 * ((r + 1) / 2)) := by ring
        _ = (k / 2) * (r + 1) := by rw [he]
        _ = (k / 2) * r + k / 2 := by ring
    _ = g ^ (k / 2) := by
      rw [pow_add, Nat.mul_comm (k / 2) r, pow_mul, hg, one_pow, one_mul]

/-- Decode an exponent by asking the oracle once per round. The output is
`(recovered exponent, number of oracle calls)`. -/
def parityDecode (oracle : G → Bool) (g : G) (r : ℕ) : ℕ → G → ℕ × ℕ
  | 0, _ => (0, 0)
  | n + 1, Q =>
      let b : ℕ := if oracle Q then 1 else 0
      let Q' := (Q * g ^ (r - b)) ^ ((r + 1) / 2)
      let out := parityDecode oracle g r n Q'
      (b + 2 * out.1, out.2 + 1)

/-- The structurally recursive decoder makes exactly one oracle call per
round. -/
theorem parityDecode_calls (oracle : G → Bool) (n : ℕ) (Q : G) :
    (parityDecode oracle g r n Q).2 = n := by
  induction n generalizing Q with
  | zero => rfl
  | succ n ih => simp [parityDecode, ih]

/-- Correctness of the exact parity decoder on every canonical exponent
that fits in `n` bits. -/
theorem parityDecode_correct (hr : Odd r) (hg : g ^ r = 1)
    (oracle : G → Bool)
    (hexact : ∀ k < r, oracle (g ^ k) = decide (k % 2 = 1))
    (n : ℕ) : ∀ k < r, k < 2 ^ n →
      (parityDecode oracle g r n (g ^ k)).1 = k := by
  induction n with
  | zero =>
      intro k hk hkn
      have : k = 0 := by omega
      subst k
      rfl
  | succ n ih =>
      intro k hk hkn
      have hbit : (if oracle (g ^ k) then 1 else 0) = k % 2 := by
        rw [hexact k hk]
        by_cases h : k % 2 = 1
        · simp [h]
        · simp [h]
          omega
      have hdivlt : k / 2 < r := by omega
      have hdivpow : k / 2 < 2 ^ n := by
        rw [pow_succ] at hkn
        omega
      simp only [parityDecode, hbit]
      rw [parityStep_pow g r hr hg k hk, ih (k / 2) hdivlt hdivpow]
      omega

/-- IMG09-L20: an exact parity-of-log oracle recovers every logarithm in an
odd-order cyclic group using `Nat.size r` (the bit length of `r`) calls. -/
theorem exact_parity_oracle_recovers_log (hr : Odd r) (hg : g ^ r = 1)
    (hcover : ∀ Q : G, ∃ k < r, g ^ k = Q)
    (oracle : G → Bool)
    (hexact : ∀ k < r, oracle (g ^ k) = decide (k % 2 = 1))
    (Q : G) :
    let out := parityDecode oracle g r (Nat.size r) Q
    out.1 < r ∧ g ^ out.1 = Q ∧ out.2 = Nat.size r := by
  obtain ⟨k, hk, hQ⟩ := hcover Q
  subst Q
  have hkn : k < 2 ^ Nat.size r := lt_trans hk (Nat.lt_size_self r)
  have hc := parityDecode_correct g r hr hg oracle hexact (Nat.size r) k hk hkn
  constructor
  · rw [hc]
    exact hk
  constructor
  · rw [hc]
  · exact parityDecode_calls g r oracle (Nat.size r) (g ^ k)

end CryptoLean.Group
