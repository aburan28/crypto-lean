import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases

set_option autoImplicit false

/-!
# Parity-of-log oracle: the sign obstruction

The group-theoretic obstruction in `sections/IMG07.md`: a finite group of odd
order has no nontrivial homomorphism to a group of exponent two. The source's
prime-order case is the specialization below.
-/

namespace CryptoLean.Group

/-- Every homomorphism from a finite group of odd order to a group of
exponent two is trivial. -/
theorem hom_to_exponent_two_trivial_of_odd_card
    {G H : Type*} [Group G] [Group H] [Finite G]
    (hodd : Odd (Nat.card G)) (hexp : ∀ y : H, y ^ 2 = 1)
    (f : G →* H) : f = 1 := by
  ext g
  have hcard : orderOf (f g) ∣ Nat.card G :=
    (orderOf_map_dvd f g).trans (orderOf_dvd_natCard g)
  have htwo : orderOf (f g) ∣ 2 := orderOf_dvd_of_pow_eq_one (hexp (f g))
  have hone : orderOf (f g) = 1 :=
    Nat.eq_one_of_dvd_coprimes hodd.coprime_two_right hcard htwo
  exact orderOf_eq_one_iff.mp hone

/-- The sign obstruction for an odd prime-order group, as in
`sections/IMG07.md` (L13–L16). The primality assumption is retained to match
the source; odd order alone suffices. -/
theorem hom_to_zmod2_trivial_of_odd_prime_card
    {G : Type*} [Group G] [Fintype G]
    (_hp : (Fintype.card G).Prime) (hodd : Odd (Fintype.card G))
    (f : G →* Multiplicative (ZMod 2)) : f = 1 := by
  apply hom_to_exponent_two_trivial_of_odd_card
    (show Odd (Nat.card G) by simpa only [Nat.card_eq_fintype_card] using hodd)
  intro y
  fin_cases y <;> decide

end CryptoLean.Group
