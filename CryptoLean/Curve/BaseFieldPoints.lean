import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.FieldTheory.Finite.Basic

/-! Algebra maps fix the base-field points of a Weierstrass curve.

For a Weierstrass curve `W` over a field `K`, every `K`-algebra map `f : L →ₐ[K] L'` acts on the
image of `W(K)` in `W(L)` as the inclusion into `W(L')`: the Galois action, and in particular the
Frobenius, fixes `K`-rational points. Over a finite field `F_q` this says that the `q`-power
Frobenius induces the identity on `E(F_q)`, so an endomorphism `u + v·π` acts on `E(F_q)` as
`u + v`.

Consumer: isogeny-labs/workspace `docs/notes/p192-protocol-rerun-20261125/lean` (`P192CM`), where
the finite-field case (`map_frobeniusAlgHom_eq_id`) was first proved study-locally and listed as
an upstream candidate. A second fit is `CryptoLean.Secp256k1.M16FrobeniusPointSplit`, whose
`frobeniusPoint` is `Point.map` along a Frobenius `K`-algebra map; that module is not changed here.

Reference: Silverman, *The Arithmetic of Elliptic Curves*, §III.1 and §III.4 (Galois action on
`E(K̄)`; `E(K)` is its fixed set) and §V.1 (the `q`-power Frobenius over `F_q`). Every proof below
is an application of Mathlib's `Point.map_map`, `Point.map_id` and `AlgHom.subsingleton_id`. No
isogeny or endomorphism-ring statement. -/
set_option autoImplicit false
namespace CryptoLean.BaseFieldPoints
open WeierstrassCurve WeierstrassCurve.Affine

variable {K : Type*} [Field K] [DecidableEq K] (W : Affine K)

/-- **Algebra maps fix base-field points.** For any `K`-algebra map `f : L →ₐ[K] L'`, applying `f`
to the image of a `K`-rational point in `W(L)` gives its image in `W(L')`. -/
theorem map_map_ofId {L L' : Type*} [Field L] [Field L'] [DecidableEq L] [DecidableEq L']
    [Algebra K L] [Algebra K L'] (f : L →ₐ[K] L') (P : (W⁄K).Point) :
    Point.map (W' := W) f (Point.map (W' := W) (Algebra.ofId K L) P) =
      Point.map (W' := W) (Algebra.ofId K L') P := by
  rw [Point.map_map, Subsingleton.elim (f.comp (Algebra.ofId K L)) (Algebra.ofId K L')]

/-- Every `K`-algebra endomorphism of `K` induces the identity on `W(K)`. -/
theorem map_eq_id (f : K →ₐ[K] K) : Point.map (W' := W) f = AddMonoidHom.id (W⁄K).Point := by
  ext P
  rw [Subsingleton.elim f (Algebra.ofId K K)]
  exact Point.map_id P

variable [Fintype K]

/-- **Frobenius is the identity on `E(F_q)`.** Over a finite field `K` with `q` elements, the
endomorphism of `W(K)` induced by the `q`-power Frobenius is the identity. -/
theorem map_frobeniusAlgHom_eq_id :
    Point.map (W' := W) (FiniteField.frobeniusAlgHom K K) = AddMonoidHom.id (W⁄K).Point :=
  map_eq_id W _

/-- **Frobenius fixes the image of `E(F_q)` in `E(L)`.** For any field `L` that is a `K`-algebra,
the `q`-power Frobenius of `L` fixes every point coming from `W(K)`. -/
theorem frobeniusAlgHom_map_ofId {L : Type*} [Field L] [DecidableEq L] [Algebra K L]
    (P : (W⁄K).Point) :
    Point.map (W' := W) (FiniteField.frobeniusAlgHom K L) (Point.map (W' := W) (Algebra.ofId K L) P) =
      Point.map (W' := W) (Algebra.ofId K L) P :=
  map_map_ofId W _ P

end CryptoLean.BaseFieldPoints
