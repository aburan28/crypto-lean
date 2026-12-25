import Init

/-!
# Finite capacity bound for assigned subset incidences

In the fixed-genus directional-prefix argument, each sampled subset is
assigned to a section that vanishes on it. If every section can account
for at most `R` subsets, these buckets give the incidence lower bound.
This module checks that finite counting step only. Riemann--Roch,
section zero-divisor degree, the bucket construction, and binomial
cardinalities are separate geometric and combinatorial obligations.
-/

set_option autoImplicit false

namespace CryptoLean.IncidenceBuckets

/-- The total number of assigned items is at most the number of buckets
times their common capacity. -/
theorem total_length_le {α : Type} (buckets : List (List α)) (R : Nat)
    (h : ∀ b ∈ buckets, b.length ≤ R) :
    buckets.flatten.length ≤ buckets.length * R := by
  induction buckets with
  | nil => simp
  | cons b rest ih =>
    have hb : b.length ≤ R := h b (by simp)
    have hr : ∀ x ∈ rest, x.length ≤ R := by
      intro x hx
      exact h x (by simp [hx])
    have hrest := ih hr
    simp [List.flatten_cons, List.length_append, List.length_cons,
      Nat.add_mul] at *
    omega

#print axioms total_length_le

end CryptoLean.IncidenceBuckets
