import CryptoLean.Curve.ConductorGapBridges

/-!
# The K-163 degree-45,641 conductor gap does not change subgroup logarithms

The degree-45,641 isogeny lane concerns a prime outside the NIST sect163k1
cryptographic subgroup order.  Consequently, any forward map with a dual
whose composition is multiplication by 45,641 preserves the order of the
NIST generator and transfers discrete logarithms without changing them.

This is an exact transfer statement.  It does not compare the cost of group
arithmetic on the two endpoint curves.
-/

set_option autoImplicit false

namespace CryptoLean.Curve.K163ConductorGap

open CryptoLean.ConductorGap

/-- The prime order of the NIST sect163k1 base-point subgroup. -/
def subgroupOrder : ℕ :=
  0x04000000000000000000020108A2E0CC0D99F8A5EF

/-- The degree-45,641 conductor prime is not the K-163 DLP prime. -/
theorem subgroupOrder_mod_gapPrime : subgroupOrder % 45641 = 28386 := by
  decide +kernel

/-- Hence the degree and the cryptographic subgroup order are coprime. -/
theorem gapDegree_coprime_subgroupOrder : Nat.Coprime 45641 subgroupOrder := by
  decide +kernel

section Transfer

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- A degree-45,641 map with its dual preserves the order of the K-163
generator. -/
theorem map_generator_order_eq
    (φ : G →+ H) (ψ : H →+ G)
    (hdual : ∀ x, ψ (φ x) = 45641 • x)
    {P : G} (hP : addOrderOf P = subgroupOrder) :
    addOrderOf (φ P) = subgroupOrder := by
  rw [← hP]
  apply addOrderOf_map_eq φ ψ 45641 hdual
  rw [hP]
  exact gapDegree_coprime_subgroupOrder

/-- Any logarithm obtained after a degree-45,641 isogeny is the same
logarithm in the original K-163 subgroup. -/
theorem dlog_transfer_degree45641
    (φ : G →+ H) (ψ : H →+ G)
    (hdual : ∀ x, ψ (φ x) = 45641 • x)
    {P Q : G} (hP : addOrderOf P = subgroupOrder)
    (hQ : Q ∈ AddSubgroup.zmultiples P) {k : ℤ}
    (hk : φ Q = k • φ P) : Q = k • P := by
  apply dlog_transfer φ ψ 45641 hdual _ hQ hk
  rw [hP]
  exact gapDegree_coprime_subgroupOrder

end Transfer

#print axioms subgroupOrder_mod_gapPrime
#print axioms gapDegree_coprime_subgroupOrder
#print axioms map_generator_order_eq
#print axioms dlog_transfer_degree45641

end CryptoLean.Curve.K163ConductorGap
