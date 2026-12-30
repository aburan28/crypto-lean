import CryptoLean.Group.CoprimeTransport
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Discrete-log transport from a torsion kernel

`CryptoLean.Transport.dlog_transport_iff` transports a discrete logarithm along
`f : A →+ B` when an explicit reverse map `back` with `back ∘ f = d • id` on the
subgroup is supplied. The laws here need only the kernel: if every element of
the subgroup that `f` kills is `m`-torsion, and every element of the subgroup is
killed by some natural number coprime to `m`, then `f` is injective on the
subgroup, discrete logarithms transport, and the image has the same cardinality.
`ker_torsion_of_dual` shows that the reverse-map hypothesis implies the kernel
hypothesis, so these laws apply wherever `dlog_transport_iff` does.

Consumer: `isogeny-labs/crypto`, `research/g3_affine_isogeny_points_20261202`
(Prop 1 of its `THEORY.md`): a genus-3 `(2,2,2)`-isogeny whose kernel `K ⊆ J[2]`
is known while no dual map is constructed. Reference: elementary group theory
(the order of an element divides every annihilator).

Like `PointIsogeny` in `docs/DESIGN.md` §3.3, these are statements about group
homomorphisms. They say nothing about morphisms of curves or varieties, and
nothing about the cost of evaluating `f`.
-/

set_option autoImplicit false
namespace CryptoLean.Transport
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- An element killed by `m` and by some `n` coprime to `m` is zero. -/
theorem eq_zero_of_coprime_nsmul {x : A} {m n : ℕ} (hmn : m.Coprime n)
    (hm : m • x = 0) (hn : n • x = 0) : x = 0 :=
  AddMonoid.addOrderOf_eq_one_iff.mp
    (Nat.eq_one_of_dvd_coprimes hmn (addOrderOf_dvd_of_nsmul_eq_zero hm)
      (addOrderOf_dvd_of_nsmul_eq_zero hn))

/-- If `f` kills only `m`-torsion elements of `S`, and each element of `S` is
killed by some number coprime to `m`, then `f` is injective on `S`. -/
theorem injOn_of_ker_torsion (S : AddSubgroup A) (f : A →+ B) (m : ℕ)
    (hker : ∀ x ∈ S, f x = 0 → m • x = 0)
    (hS : ∀ x ∈ S, ∃ n : ℕ, m.Coprime n ∧ n • x = 0) :
    Set.InjOn f S := by
  intro x hx y hy hxy
  have hsub : x - y ∈ S := S.sub_mem hx hy
  obtain ⟨n, hmn, hn⟩ := hS (x - y) hsub
  have h0 : f (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_coprime_nsmul hmn (hker _ hsub h0) hn)

/-- Discrete-log transport from a torsion kernel, in the orientation of
`dlog_transport_iff`. -/
theorem dlog_transport_iff_of_ker_torsion (S : AddSubgroup A) (f : A →+ B) (m : ℕ)
    (hker : ∀ x ∈ S, f x = 0 → m • x = 0)
    (hS : ∀ x ∈ S, ∃ n : ℕ, m.Coprime n ∧ n • x = 0)
    (G Q : S) (k : ℤ) :
    k • f (G : A) = f (Q : A) ↔ k • G = Q := by
  constructor
  · intro h
    apply Subtype.ext
    rw [AddSubgroup.coe_zsmul]
    exact injOn_of_ker_torsion S f m hker hS (S.zsmul_mem G.2 k) Q.2
      ((map_zsmul f k (G : A)).trans h)
  · intro h
    rw [← map_zsmul, ← AddSubgroup.coe_zsmul, h]

/-- Under the same hypotheses the image of `S` has the cardinality of `S`. -/
theorem card_map_of_ker_torsion (S : AddSubgroup A) (f : A →+ B) (m : ℕ)
    (hker : ∀ x ∈ S, f x = 0 → m • x = 0)
    (hS : ∀ x ∈ S, ∃ n : ℕ, m.Coprime n ∧ n • x = 0) :
    Nat.card (S.map f) = Nat.card S := by
  calc Nat.card (S.map f) = Nat.card (f '' (S : Set A)) := by
        rw [← AddSubgroup.coe_map]; rfl
    _ = Nat.card S := Nat.card_image_of_injOn (injOn_of_ker_torsion S f m hker hS)

/-- The cardinality form of the annihilator hypothesis, as in `dlog_transport_iff`:
if `Nat.card S` is coprime to `m`, every element of `S` is killed by a number
coprime to `m`. -/
theorem coprime_annihilator_of_card (S : AddSubgroup A) (m : ℕ)
    (hc : (Nat.card S).Coprime m) :
    ∀ x ∈ S, ∃ n : ℕ, m.Coprime n ∧ n • x = 0 := by
  intro x hx
  refine ⟨Nat.card S, hc.symm, ?_⟩
  have h : Nat.card S • (⟨x, hx⟩ : S) = 0 := card_nsmul_eq_zero'
  have h' := congrArg Subtype.val h
  rw [AddSubgroup.coe_nsmul] at h'
  exact h'

/-- The reverse-map hypothesis of `dlog_transport_iff` implies the kernel
hypothesis used here, with `m = d`. -/
theorem ker_torsion_of_dual (S : AddSubgroup A) (f : A →+ B) (back : B →+ A) (d : ℕ)
    (hdual : ∀ P : S, back (f P) = d • (P : A)) :
    ∀ x ∈ S, f x = 0 → d • x = 0 := by
  intro x hx h0
  have := hdual ⟨x, hx⟩
  simp only at this
  rw [h0, map_zero] at this
  exact this.symm

end CryptoLean.Transport
