import Mathlib.Data.Nat.PrimeFin
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Rabin irreducibility criterion

This packages the standard finite-field test in the direction useful for
certificate replay: one Frobenius-closure divisibility and one coprimality
check for each prime divisor of the degree.
-/

namespace CryptoLean.Polynomial

open _root_.Polynomial

theorem degree_dvd_complementary_prime {d n : Nat} (hd : d ∣ n) (hd0 : 0 < d)
    (hlt : d < n) :
    ∃ p ∈ n.primeFactors, d ∣ n / p := by
  have hn0 : n ≠ 0 := by omega
  have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd
  have hm1 : n / d ≠ 1 := by
    intro hm
    have : d = n := by simpa [hm] using hmul
    omega
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
  obtain ⟨k, hk⟩ := hpm
  have hpn : p ∣ n := by
    use d * k
    calc
      n = d * (n / d) := hmul.symm
      _ = d * (p * k) := by rw [hk]
      _ = p * (d * k) := by ac_rfl
  refine ⟨p, hp.mem_primeFactors hpn hn0, ?_⟩
  use k
  exact Nat.div_eq_of_eq_mul_left hp.pos <| by
    calc
      n = d * (n / d) := hmul.symm
      _ = d * (p * k) := by rw [hk]
      _ = (d * k) * p := by ac_rfl

theorem irreducible_of_rabin
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {n : Nat} {f : K[X]} (hmonic : f.Monic) (hdegree : f.natDegree = n)
    (hn : 0 < n)
    (hclosure : f ∣ X ^ (Nat.card K) ^ n - X)
    (hcoprime : ∀ p ∈ n.primeFactors,
      IsCoprime f (X ^ (Nat.card K) ^ (n / p) - X)) :
    Irreducible f := by
  have hf1 : f ≠ 1 := by
    intro hf
    subst f
    simp at hdegree
    omega
  rw [hmonic.irreducible_iff_lt_natDegree_lt hf1]
  intro g hg hgdegree hgf
  have hgpos : 0 < g.natDegree := (Finset.mem_Ioc.mp hgdegree).1
  have hgle : g.natDegree ≤ n / 2 := by
    simpa [hdegree] using (Finset.mem_Ioc.mp hgdegree).2
  have hgnu : ¬IsUnit g := by
    intro hunit
    have hg1 : g = 1 := hg.eq_one_of_isUnit hunit
    subst g
    simp at hgpos
  obtain ⟨a, ha, hag⟩ := WfDvdMonoid.exists_irreducible_factor hgnu hg.ne_zero
  have haf : a ∣ f := hag.trans hgf
  have haclosure : a ∣ X ^ (Nat.card K) ^ n - X := haf.trans hclosure
  have hadvd : a.natDegree ∣ n :=
    ha.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X haclosure
  have hapos : 0 < a.natDegree := ha.natDegree_pos
  have hale : a.natDegree ≤ g.natDegree := natDegree_le_of_dvd hag hg.ne_zero
  have halt : a.natDegree < n := by
    exact lt_of_le_of_lt (hale.trans hgle) (Nat.div_lt_self hn (by norm_num))
  obtain ⟨p, hp, hadiv⟩ := degree_dvd_complementary_prime hadvd hapos halt
  have hafrob : a ∣ X ^ (Nat.card K) ^ (n / p) - X :=
    (ha.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X).mp hadiv
  exact ha.not_isUnit ((hcoprime p hp).isUnit_of_dvd' haf hafrob)

end CryptoLean.Polynomial
