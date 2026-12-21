import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false

/-!
# The vanishing-morphism counting engine (B1 / SUBEXP-1, Lemma 4)

Formalization of the polynomial zero-count of
`crypto:research/subexp_vanishing_morphism_20261213/README.md` §6 (PR
crypto#8052, conductor T-663) — the "counting part" of probe P1 in
`crypto:research/ecdlp_subexp_ideas_20261110/README.md` §6, which fixes the
constant of the algebraic-transfer rigidity lemma (Lemma A there).

The note's Lemma 4 counts the affine `F_p`-zeros of a polynomial
`P ∈ F_p[x,y]` of total degree `≤ D` with `P ∉ (y²−x³−ax−b)`, via the
resultant of `P(x,·)` and `y²−c(x)` (degree `≤ 3D`, two points per root):
at most `6D` zeros. This file proves the same `6D` bound for the *normal
form* of `P` modulo the curve ideal: if

```
P ≡ u(x) + v(x)·y   (mod y² − c(x)),   c(x) = x³ + a·x + b,
2·natDegree(u) ≤ 3·D,   2·natDegree(v) ≤ 3·(D−1),   1 ≤ D,
```

then the affine points of `E(F_p)` at which `P` vanishes number at most
`6·D`. The degree bounds are exactly what `totalDegree ≤ D` yields after
reducing `y² = c(x)`: an even monomial `x^i y^{2k}` (`i+2k ≤ D`) lands in
`u` with degree `i+3k ≤ 3D/2`; an odd monomial `x^i y^{2k+1}`
(`i+2k+1 ≤ D`) lands in `v` with degree `i+3k ≤ 3(D−1)/2`. The division
step itself is `Polynomial.modByMonic` division of `P` (viewed in `y` over
`F_p[x]`) by the monic `y² − c(x)`; it is standard and is recorded in the
note rather than restated here.

The proof is elementary. `W := u² − c·v²` is nonzero by a parity argument on
degrees (`u² = c·v²` with `u,v ≠ 0` forces `2·natDegree(u) = 3 +
2·natDegree(v)`, even = odd), so it has at most `natDegree(W) ≤ 3D` roots.
Where `v(x) ≠ 0` a zero forces `y = −u(x)/v(x)` — one point per root of `W`.
Where `v(x) = 0` it forces `u(x) = 0` — at most `max(natDegree u,
natDegree v) ≤ 3D/2` values of `x`, and `y² = c(x)` has at most two roots.
Total: `3D + 3D = 6D`.

No PCC claim is minted here; this is the counting engine behind the note's
desk proofs.
-/

namespace CryptoLean.Polynomial.VanishingMorphism

open _root_.Polynomial
open scoped BigOperators

variable (p : ℕ) [hp : Fact p.Prime]

/-- The curve polynomial `c(x) = x³ + a·x + b` over `ZMod p`. -/
noncomputable def curvePoly (a b : ZMod p) : Polynomial (ZMod p) :=
  X ^ 3 + C a * X + C b

theorem curvePoly_natDegree (a b : ZMod p) : (curvePoly p a b).natDegree = 3 := by
  have hx3 : (X ^ 3 : Polynomial (ZMod p)).natDegree = 3 := by simp
  have hle : (C a * X).natDegree ≤ 1 := by
    calc (C a * X).natDegree
        ≤ (C a).natDegree + X.natDegree := natDegree_mul_le
      _ = 0 + 1 := by simp
  have hlt : (C a * X).natDegree < (X ^ 3 : Polynomial (ZMod p)).natDegree := by omega
  have hA : (X ^ 3 + C a * X : Polynomial (ZMod p)).natDegree = 3 :=
    (natDegree_add_eq_left_of_natDegree_lt hlt).trans hx3
  have hB : (curvePoly p a b).natDegree = (X ^ 3 + C a * X).natDegree :=
    natDegree_add_eq_left_of_natDegree_lt (by
      have hc : (C b : Polynomial (ZMod p)).natDegree ≤ 0 := by simp
      omega)
  rw [hB, hA]

theorem curvePoly_ne_zero (a b : ZMod p) : curvePoly p a b ≠ 0 := by
  have h : (curvePoly p a b).natDegree = 3 := curvePoly_natDegree p a b
  intro hz
  rw [hz] at h
  exact absurd h (by decide : (0 : ℕ) ≠ 3)

/-- The affine zero set of the normal-form polynomial `u(x) + v(x)·y` on
`E(F_p)`: the pairs `(x,y)` with `y² = x³+ax+b` and `u(x) + v(x)·y = 0`. -/
noncomputable def normalFormZeroSet (a b : ZMod p) (u v : Polynomial (ZMod p)) :
    Finset (ZMod p × ZMod p) :=
  Finset.univ.filter (fun xy =>
    xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b ∧
    Polynomial.eval xy.1 u + Polynomial.eval xy.1 v * xy.2 = 0)

/-- The degree-parity obstruction: `u² = c·v²` forces `u = v = 0`. -/
theorem sq_eq_mul_sq_imp (a b : ZMod p) (u v : Polynomial (ZMod p))
    (h : u ^ 2 = curvePoly p a b * v ^ 2) : u = 0 ∧ v = 0 := by
  by_cases hv : v = 0
  · have hu : u ^ 2 = 0 := by simpa [hv] using h
    exact ⟨by simpa using hu, hv⟩
  · by_cases hu : u = 0
    · have hcv : curvePoly p a b ≠ 0 := curvePoly_ne_zero p a b
      have hv2 : v ^ 2 ≠ 0 := fun hz => hv (by simpa using hz)
      have : curvePoly p a b * v ^ 2 = 0 := by simpa [hu] using h.symm
      exact absurd (mul_eq_zero.mp this) (fun
        | .inl hc => hcv hc
        | .inr hz => hv2 hz)
    · have hdeg : (u ^ 2).natDegree = (curvePoly p a b * v ^ 2).natDegree := by
        rw [h]
      have hu2 : (u ^ 2).natDegree = 2 * u.natDegree := by
        rw [natDegree_pow]
      have hcv2 : (curvePoly p a b * v ^ 2).natDegree =
          3 + 2 * v.natDegree := by
        rw [natDegree_mul (curvePoly_ne_zero p a b)
          (fun hz => hv (by simpa using hz))]
        rw [curvePoly_natDegree p a b, natDegree_pow]
      rw [hu2, hcv2] at hdeg
      omega

/-- `W = u² − c·v²` has degree at most `3D`. -/
theorem W_natDegree_le (a b : ZMod p) (u v : Polynomial (ZMod p)) (D : ℕ)
    (hdu : 2 * u.natDegree ≤ 3 * D) (hdv : 2 * v.natDegree ≤ 3 * (D - 1))
    (hD : 1 ≤ D) :
    (u ^ 2 - curvePoly p a b * v ^ 2).natDegree ≤ 3 * D := by
  have h1 : (u ^ 2).natDegree ≤ 3 * D := by
    rw [natDegree_pow]
    exact hdu
  have h2 : (curvePoly p a b * v ^ 2).natDegree ≤ 3 * D := by
    by_cases hv : v = 0
    · simp [hv]
    · have : (curvePoly p a b * v ^ 2).natDegree =
          3 + 2 * v.natDegree := by
        rw [natDegree_mul (curvePoly_ne_zero p a b)
          (fun hz => hv (by simpa using hz))]
        rw [curvePoly_natDegree p a b, natDegree_pow]
      rw [this]
      omega
  have h3 : (u ^ 2 - curvePoly p a b * v ^ 2).natDegree ≤
      max (u ^ 2).natDegree (curvePoly p a b * v ^ 2).natDegree :=
    natDegree_sub_le _ _
  calc (u ^ 2 - curvePoly p a b * v ^ 2).natDegree
      ≤ max (u ^ 2).natDegree (curvePoly p a b * v ^ 2).natDegree := h3
    _ ≤ max (3 * D) (3 * D) := max_le_max h1 h2
    _ = 3 * D := by simp

theorem W_ne_zero_of_normalForm (a b : ZMod p) (u v : Polynomial (ZMod p))
    (hne : u ≠ 0 ∨ v ≠ 0) : u ^ 2 - curvePoly p a b * v ^ 2 ≠ 0 := by
  intro h
  have hsq : u ^ 2 = curvePoly p a b * v ^ 2 := by
    rw [sub_eq_zero] at h; exact h
  rcases sq_eq_mul_sq_imp p a b u v hsq with ⟨hu, hv⟩
  rcases hne with hu' | hv'
  · exact hu' hu
  · exact hv' hv

theorem roots_W_card_le (a b : ZMod p) (u v : Polynomial (ZMod p)) (D : ℕ)
    (hdu : 2 * u.natDegree ≤ 3 * D) (hdv : 2 * v.natDegree ≤ 3 * (D - 1))
    (hne : u ≠ 0 ∨ v ≠ 0) (hD : 1 ≤ D) :
    (Finset.univ.filter (fun x : ZMod p =>
      Polynomial.eval x (u ^ 2 - curvePoly p a b * v ^ 2) = 0)).card ≤ 3 * D := by
  set W := u ^ 2 - curvePoly p a b * v ^ 2 with hWdef
  have hW : W ≠ 0 := W_ne_zero_of_normalForm p a b u v hne
  have hdeg : W.natDegree ≤ 3 * D := W_natDegree_le p a b u v D hdu hdv hD
  have hsub : (Finset.univ.filter (fun x => Polynomial.eval x W = 0)) ⊆
      W.roots.toFinset := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Multiset.mem_toFinset] at hx ⊢
    exact (mem_roots'.mpr ⟨hW, hx⟩)
  calc (Finset.univ.filter (fun x => Polynomial.eval x W = 0)).card
      ≤ W.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Multiset.card W.roots := Multiset.toFinset_card_le W.roots
    _ ≤ W.natDegree := card_roots' W
    _ ≤ 3 * D := hdeg

/-- Where `v(x) ≠ 0`, a zero of the normal form forces `y = −u(x)/v(x)`,
so `x` is a root of `W`; the map `(x,y) ↦ x` is injective there, giving at
most one point per root of `W`. -/
theorem case_v_ne_zero_card_le (a b : ZMod p) (u v : Polynomial (ZMod p)) (D : ℕ)
    (hdu : 2 * u.natDegree ≤ 3 * D) (hdv : 2 * v.natDegree ≤ 3 * (D - 1))
    (hne : u ≠ 0 ∨ v ≠ 0) (hD : 1 ≤ D) :
    (Finset.univ.filter (fun xy : ZMod p × ZMod p =>
      xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b ∧
      Polynomial.eval xy.1 u + Polynomial.eval xy.1 v * xy.2 = 0 ∧
      Polynomial.eval xy.1 v ≠ 0)).card ≤ 3 * D := by
  set S := Finset.univ.filter (fun xy : ZMod p × ZMod p =>
    xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b ∧
    Polynomial.eval xy.1 u + Polynomial.eval xy.1 v * xy.2 = 0 ∧
    Polynomial.eval xy.1 v ≠ 0) with hSdef
  -- The map (x,y) ↦ x is injective on S, and its image lies in the roots of
  -- W, which has at most 3D elements.
  have hinj : Set.InjOn Prod.fst (S : Set (ZMod p × ZMod p)) := by
    intro xy1 hxy1 xy2 hxy2 hxy
    simp only [hSdef, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hxy1 hxy2
    have h3 : Polynomial.eval xy1.1 u + Polynomial.eval xy1.1 v * xy1.2 = 0 := hxy1.2.1
    have h4 : Polynomial.eval xy2.1 u + Polynomial.eval xy2.1 v * xy2.2 = 0 := hxy2.2.1
    have h5 : Polynomial.eval xy1.1 v ≠ 0 := hxy1.2.2
    have hxy12 : xy1.1 = xy2.1 := hxy
    have h4' : Polynomial.eval xy1.1 u + Polynomial.eval xy1.1 v * xy2.2 = 0 := by
      rwa [← hxy12] at h4
    have h7 : Polynomial.eval xy1.1 v * xy1.2 = -Polynomial.eval xy1.1 u := by
      linear_combination h3
    have h8 : Polynomial.eval xy1.1 v * xy2.2 = -Polynomial.eval xy1.1 u := by
      linear_combination h4'
    have h9 : Polynomial.eval xy1.1 v * xy1.2 = Polynomial.eval xy1.1 v * xy2.2 := by
      rw [h7, h8]
    exact Prod.ext hxy12 (mul_left_cancel₀ h5 (by linear_combination h9))
  have himage : S.image Prod.fst ⊆
      Finset.univ.filter (fun x =>
        Polynomial.eval x (u ^ 2 - curvePoly p a b * v ^ 2) = 0) := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rcases hx with ⟨xy, hxy, hxyx⟩
    simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
    have hcurve : xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b := hxy.1
    have hzero : Polynomial.eval xy.1 u + Polynomial.eval xy.1 v * xy.2 = 0 := hxy.2.1
    have hvx : Polynomial.eval xy.1 v ≠ 0 := hxy.2.2
    -- y = -u(x)/v(x), so u(x)^2 = c(x) * v(x)^2
    have hWx : Polynomial.eval xy.1 (u ^ 2 - curvePoly p a b * v ^ 2) = 0 := by
      have h1 : Polynomial.eval xy.1 (u ^ 2) = Polynomial.eval xy.1 u ^ 2 := by
        calc Polynomial.eval xy.1 (u ^ 2)
            = Polynomial.eval xy.1 (u * u) := by rw [pow_two]
          _ = Polynomial.eval xy.1 u * Polynomial.eval xy.1 u := by rw [eval_mul]
          _ = Polynomial.eval xy.1 u ^ 2 := by rw [← pow_two]
      have h3 : Polynomial.eval xy.1 (curvePoly p a b) =
          xy.1 ^ 3 + a * xy.1 + b := by
        simp only [curvePoly, eval_add, eval_mul, eval_C, eval_X, eval_pow]
      have h2 : Polynomial.eval xy.1 (curvePoly p a b * v ^ 2) =
          (xy.1 ^ 3 + a * xy.1 + b) * Polynomial.eval xy.1 v ^ 2 := by
        calc Polynomial.eval xy.1 (curvePoly p a b * v ^ 2)
            = Polynomial.eval xy.1 (curvePoly p a b) *
                Polynomial.eval xy.1 (v ^ 2) := by rw [eval_mul]
          _ = (xy.1 ^ 3 + a * xy.1 + b) * Polynomial.eval xy.1 (v * v) := by
                rw [h3, pow_two]
          _ = (xy.1 ^ 3 + a * xy.1 + b) *
              (Polynomial.eval xy.1 v * Polynomial.eval xy.1 v) := by
                rw [eval_mul]
          _ = (xy.1 ^ 3 + a * xy.1 + b) * Polynomial.eval xy.1 v ^ 2 := by
                rw [← pow_two]
      have h4 : Polynomial.eval xy.1 u ^ 2 =
          (xy.1 ^ 3 + a * xy.1 + b) * Polynomial.eval xy.1 v ^ 2 := by
        have hzero' : Polynomial.eval xy.1 v * xy.2 = -Polynomial.eval xy.1 u := by
          linear_combination hzero
        have h5 : xy.2 = -Polynomial.eval xy.1 u / Polynomial.eval xy.1 v := by
          field_simp [hvx] at hzero' ⊢
          linear_combination hzero'
        rw [h5] at hcurve
        field_simp [hvx] at hcurve ⊢
        linear_combination hcurve
      rw [eval_sub, h1, h2, sub_eq_zero]
      exact h4
    rwa [← hxyx]
  calc S.card
      ≤ (S.image Prod.fst).card := by
        rw [Finset.card_image_of_injOn hinj]
    _ ≤ (Finset.univ.filter (fun x =>
          Polynomial.eval x (u ^ 2 - curvePoly p a b * v ^ 2) = 0)).card :=
        Finset.card_le_card himage
    _ ≤ 3 * D := roots_W_card_le p a b u v D hdu hdv hne hD

/-- Where `v(x) = 0`, a zero of the normal form forces `u(x) = 0`; such `x`
is a common root of `u` and `v`, and `y² = c(x)` has at most two roots. -/
theorem case_v_zero_card_le (a b : ZMod p) (u v : Polynomial (ZMod p)) (D : ℕ)
    (hdu : 2 * u.natDegree ≤ 3 * D) (hdv : 2 * v.natDegree ≤ 3 * (D - 1))
    (hne : u ≠ 0 ∨ v ≠ 0) (hD : 1 ≤ D) :
    (Finset.univ.filter (fun xy : ZMod p × ZMod p =>
      xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b ∧
      Polynomial.eval xy.1 u + Polynomial.eval xy.1 v * xy.2 = 0 ∧
      Polynomial.eval xy.1 v = 0)).card ≤ 3 * D := by
  -- common roots of u and v: at most max(du, dv) values of x
  have hcommon : (Finset.univ.filter (fun x : ZMod p =>
      Polynomial.eval x u = 0 ∧ Polynomial.eval x v = 0)).card ≤
      max u.natDegree v.natDegree := by
    by_cases hu : u = 0
    · have hv : v ≠ 0 := by
        intro hv0
        rcases hne with hu' | hv'
        · simp_all
        · exact hv' hv0
      calc (Finset.univ.filter (fun x =>
            Polynomial.eval x u = 0 ∧ Polynomial.eval x v = 0)).card
          ≤ (Finset.univ.filter (fun x => Polynomial.eval x v = 0)).card := by
            refine Finset.card_le_card ?_
            intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact hx.2
        _ ≤ v.natDegree := by
            have hsub : (Finset.univ.filter (fun x => Polynomial.eval x v = 0)) ⊆
                v.roots.toFinset := by
              intro x hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                Multiset.mem_toFinset] at hx ⊢
              exact (mem_roots'.mpr ⟨hv, hx⟩)
            calc (Finset.univ.filter (fun x => Polynomial.eval x v = 0)).card
                ≤ v.roots.toFinset.card := Finset.card_le_card hsub
              _ ≤ Multiset.card v.roots := Multiset.toFinset_card_le v.roots
              _ ≤ v.natDegree := card_roots' v
        _ ≤ max u.natDegree v.natDegree := le_max_right _ _
    · calc (Finset.univ.filter (fun x =>
            Polynomial.eval x u = 0 ∧ Polynomial.eval x v = 0)).card
          ≤ (Finset.univ.filter (fun x => Polynomial.eval x u = 0)).card := by
            refine Finset.card_le_card ?_
            intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact hx.1
        _ ≤ u.natDegree := by
            have hsub : (Finset.univ.filter (fun x => Polynomial.eval x u = 0)) ⊆
                u.roots.toFinset := by
              intro x hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                Multiset.mem_toFinset] at hx ⊢
              exact (mem_roots'.mpr ⟨hu, hx⟩)
            calc (Finset.univ.filter (fun x => Polynomial.eval x u = 0)).card
                ≤ u.roots.toFinset.card := Finset.card_le_card hsub
              _ ≤ Multiset.card u.roots := Multiset.toFinset_card_le u.roots
              _ ≤ u.natDegree := card_roots' u
        _ ≤ max u.natDegree v.natDegree := le_max_left _ _
  -- each common root x contributes at most 2 points (y² = c(x))
  have hfiber : ∀ x : ZMod p,
      (Finset.univ.filter (fun y : ZMod p =>
        y ^ 2 = x ^ 3 + a * x + b)).card ≤ 2 := by
    intro x
    have hX2 : (X ^ 2 : Polynomial (ZMod p)).natDegree = 2 := by simp
    have hlt : (C (x ^ 3 + a * x + b) : Polynomial (ZMod p)).natDegree <
        (X ^ 2 : Polynomial (ZMod p)).natDegree := by
      rw [natDegree_C, hX2]
      simp
    have hnd : (X ^ 2 - C (x ^ 3 + a * x + b)).natDegree = 2 :=
      (natDegree_sub_eq_left_of_natDegree_lt hlt).trans hX2
    have hne : (X ^ 2 - C (x ^ 3 + a * x + b) : Polynomial (ZMod p)) ≠ 0 := by
      intro h
      rw [h] at hnd
      simp at hnd
    have hsub : (Finset.univ.filter (fun y => y ^ 2 = x ^ 3 + a * x + b)) ⊆
        (X ^ 2 - C (x ^ 3 + a * x + b)).roots.toFinset := by
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Multiset.mem_toFinset] at hy ⊢
      exact (mem_roots'.mpr ⟨hne, by
        simp only [IsRoot, eval_sub, eval_X, eval_C, eval_pow] at hy ⊢
        linear_combination hy⟩)
    calc (Finset.univ.filter (fun y => y ^ 2 = x ^ 3 + a * x + b)).card
        ≤ (X ^ 2 - C (x ^ 3 + a * x + b)).roots.toFinset.card :=
          Finset.card_le_card hsub
      _ ≤ Multiset.card (X ^ 2 - C (x ^ 3 + a * x + b)).roots :=
          Multiset.toFinset_card_le _
      _ ≤ (X ^ 2 - C (x ^ 3 + a * x + b)).natDegree := card_roots' _
      _ = 2 := hnd
  -- the zero set is contained in the union over common roots of the fibers
  set T := Finset.univ.filter (fun xy : ZMod p × ZMod p =>
    xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b ∧
    Polynomial.eval xy.1 u + Polynomial.eval xy.1 v * xy.2 = 0 ∧
    Polynomial.eval xy.1 v = 0) with hTdef
  have hsubset : T ⊆
      Finset.biUnion (Finset.univ.filter (fun x =>
          Polynomial.eval x u = 0 ∧ Polynomial.eval x v = 0))
        (fun x => ({x} : Finset (ZMod p)) ×ˢ
          Finset.univ.filter (fun y => y ^ 2 = x ^ 3 + a * x + b)) := by
    intro xy hxy
    simp only [hTdef, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion] at hxy ⊢
    have hcurve : xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b := hxy.1
    have hzero : Polynomial.eval xy.1 u + Polynomial.eval xy.1 v * xy.2 = 0 := hxy.2.1
    have hvx : Polynomial.eval xy.1 v = 0 := hxy.2.2
    have hu : Polynomial.eval xy.1 u = 0 := by
      rw [hvx, zero_mul, add_zero] at hzero
      exact hzero
    exact ⟨xy.1, ⟨hu, hvx⟩,
      Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr rfl,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcurve⟩⟩⟩
  calc T.card
      ≤ (Finset.biUnion (Finset.univ.filter (fun x =>
            Polynomial.eval x u = 0 ∧ Polynomial.eval x v = 0))
          (fun x => ({x} : Finset (ZMod p)) ×ˢ
            Finset.univ.filter (fun y => y ^ 2 = x ^ 3 + a * x + b))).card :=
        Finset.card_le_card hsubset
    _ ≤ ∑ x ∈ Finset.univ.filter (fun x =>
          Polynomial.eval x u = 0 ∧ Polynomial.eval x v = 0),
          (({x} : Finset (ZMod p)) ×ˢ
            Finset.univ.filter (fun y => y ^ 2 = x ^ 3 + a * x + b)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ x ∈ Finset.univ.filter (fun x =>
          Polynomial.eval x u = 0 ∧ Polynomial.eval x v = 0),
          (Finset.univ.filter (fun y => y ^ 2 = x ^ 3 + a * x + b)).card := by
        refine Finset.sum_le_sum (fun x _ => ?_)
        rw [Finset.card_product]
        simp
    _ ≤ ∑ _x ∈ Finset.univ.filter (fun x =>
          Polynomial.eval x u = 0 ∧ Polynomial.eval x v = 0), 2 :=
        Finset.sum_le_sum (fun x _ => hfiber x)
    _ = 2 * (Finset.univ.filter (fun x =>
          Polynomial.eval x u = 0 ∧ Polynomial.eval x v = 0)).card := by
        rw [Finset.sum_const, Nat.nsmul_eq_mul]
        ring
    _ ≤ 2 * max u.natDegree v.natDegree := by
        refine mul_le_mul_of_nonneg_left hcommon (by decide)
    _ ≤ 2 * (3 * D / 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by decide)
        have h1 : u.natDegree ≤ 3 * D / 2 := by omega
        exact max_le h1 (by omega)
    _ ≤ 3 * D := by omega

/-- **The counting engine.** The affine `F_p`-zeros of the normal form
`u(x) + v(x)·y` on `E(F_p)` number at most `6·D`. -/
theorem normalFormZeroSet_card_le
    (a b : ZMod p) (u v : Polynomial (ZMod p)) (D : ℕ)
    (hdu : 2 * u.natDegree ≤ 3 * D)
    (hdv : 2 * v.natDegree ≤ 3 * (D - 1))
    (hne : u ≠ 0 ∨ v ≠ 0) (hD : 1 ≤ D) :
    (normalFormZeroSet p a b u v).card ≤ 6 * D := by
  set A := Finset.univ.filter (fun xy : ZMod p × ZMod p =>
    xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b ∧
    Polynomial.eval xy.1 u + Polynomial.eval xy.1 v * xy.2 = 0 ∧
    Polynomial.eval xy.1 v ≠ 0) with hAdef
  set B := Finset.univ.filter (fun xy : ZMod p × ZMod p =>
    xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b ∧
    Polynomial.eval xy.1 u + Polynomial.eval xy.1 v * xy.2 = 0 ∧
    Polynomial.eval xy.1 v = 0) with hBdef
  have hsplit : normalFormZeroSet p a b u v ⊆ A ∪ B := by
    intro xy hxy
    simp only [normalFormZeroSet, hAdef, hBdef, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_union] at hxy ⊢
    by_cases hv : Polynomial.eval xy.1 v = 0
    · exact Or.inr ⟨hxy.1, hxy.2, hv⟩
    · exact Or.inl ⟨hxy.1, hxy.2, hv⟩
  calc (normalFormZeroSet p a b u v).card
      ≤ (A ∪ B).card := Finset.card_le_card hsplit
    _ ≤ A.card + B.card := Finset.card_union_le _ _
    _ ≤ 3 * D + 3 * D := by
        refine add_le_add ?_ ?_
        · rw [hAdef]
          exact case_v_ne_zero_card_le p a b u v D hdu hdv hne hD
        · rw [hBdef]
          exact case_v_zero_card_le p a b u v D hdu hdv hne hD
    _ = 6 * D := by ring

/-! ### Division step (recorded gap 1 of §9 of the note)

`P ↦` its normal form `(u, v)` modulo the curve ideal `y² − c(x)`, with the
degree bookkeeping `2·natDegree u ≤ 3D`, `2·natDegree v ≤ 3(D−1)`. This
bridges `normalFormZeroSet_card_le` to Lemma 4 as stated for an arbitrary `P`
of total degree `≤ D`: apply the division step to get `(u, v)`, then the
counting theorem.

Instance-gate note (lean-instance-gate skill, workspace trunk): the result is
an instance of the monic-division normal form for `Polynomial (Polynomial
(ZMod p))` over the monic `X² − C c`; it applies the existing Mathlib
declarations `geom_sum_mul`, `natDegree_sum_le`, `natDegree_mul_le`,
`natDegree_pow_le`, `monic_X_pow_sub_C` and `modByMonic` uniqueness rather
than re-deriving them. Inheritance table: geometric-series identity ←
`Algebra.geom_sum_mul`; degree-of-sum ← `Polynomial.natDegree_sum_le`;
degree-of-product ← `Polynomial.natDegree_mul_le` / `natDegree_pow_le`;
monicity ← `Polynomial.monic_X_pow_sub_C`. -/

/-- The divisor `y² − c(x)` is monic of `natDegree` 2 in `y`. -/
theorem curveIdeal_monic (p : ℕ) [hp : Fact p.Prime] (a b : ZMod p) :
    (X ^ 2 - C (curvePoly p a b) : Polynomial (Polynomial (ZMod p))).Monic := by
  show (X ^ 2 - C (curvePoly p a b)).leadingCoeff = 1
  have hc3 : (curvePoly p a b).natDegree = 3 := curvePoly_natDegree p a b
  have hCnd : (C (curvePoly p a b) : Polynomial (Polynomial (ZMod p))).natDegree = 0 := by
    rw [natDegree_C]
  have hXnd : (X ^ 2 : Polynomial (Polynomial (ZMod p))).natDegree = 2 := by
    rw [natDegree_pow, natDegree_X]
  have hlt : (C (curvePoly p a b) : Polynomial (Polynomial (ZMod p))).natDegree
      < (X ^ 2 : Polynomial (Polynomial (ZMod p))).natDegree := by
    rw [hCnd, hXnd]
    decide
  have hnd : (X ^ 2 - C (curvePoly p a b) : Polynomial (Polynomial (ZMod p))).natDegree = 2 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt, hXnd]
  rw [leadingCoeff, hnd, coeff_sub, coeff_X_pow, coeff_C]
  simp

/-- **Division step.** A polynomial `P` in `y` over `F_p[x]` whose every
monomial `x^i y^j` has `i + j ≤ D` reduces modulo the monic `y² − c(x)` to a
normal form `u(x) + v(x)·y` with `2·natDegree u ≤ 3D` and
`2·natDegree v ≤ 3(D−1)`. Closes recorded gap 1 of the note §9. -/
theorem normalForm_division_step (p : ℕ) [hp : Fact p.Prime] (a b : ZMod p)
    (P : Polynomial (Polynomial (ZMod p))) (D : ℕ)
    (hdeg : ∀ j : ℕ, j ≤ D → (P.coeff j).natDegree ≤ D - j)
    (hzero : ∀ j : ℕ, D < j → P.coeff j = 0) :
    ∃ u v : Polynomial (ZMod p),
      2 * u.natDegree ≤ 3 * D ∧
      2 * v.natDegree ≤ 3 * (D - 1) ∧
      ∃ q : Polynomial (Polynomial (ZMod p)),
        P = q * (X ^ 2 - C (curvePoly p a b)) + (C u + C v * X) := by
  set c := curvePoly p a b with hcdef
  have hc3 : c.natDegree = 3 := curvePoly_natDegree p a b
  set u := (∑ k ∈ Finset.range (D / 2 + 1), P.coeff (2 * k) * c ^ k) with hudef
  set v := (∑ k ∈ Finset.range ((D + 1) / 2), P.coeff (2 * k + 1) * c ^ k) with hvdef
  use u, v
  have hdu : 2 * u.natDegree ≤ 3 * D := by
    have h1 : u.natDegree ≤ D + D / 2 := by
      rw [hudef]
      refine natDegree_sum_le_of_forall_le (Finset.range (D / 2 + 1))
        (fun k => P.coeff (2 * k) * c ^ k) (fun k hk => ?_)
      have hkD : 2 * k ≤ D := by
        simp only [Finset.mem_range] at hk; omega
      have hcoe : (P.coeff (2 * k)).natDegree ≤ D - 2 * k := hdeg (2 * k) hkD
      have hkd : k ≤ D / 2 := by
        simp only [Finset.mem_range] at hk; omega
      calc (P.coeff (2 * k) * c ^ k).natDegree
          ≤ (P.coeff (2 * k)).natDegree + (c ^ k).natDegree := natDegree_mul_le
        _ ≤ (D - 2 * k) + k * c.natDegree := add_le_add hcoe natDegree_pow_le
        _ = (D - 2 * k) + k * 3 := by rw [hc3]
        _ ≤ D + D / 2 := by omega
    omega
  have hdv : 2 * v.natDegree ≤ 3 * (D - 1) := by
    have h1 : v.natDegree ≤ D + (D - 1) / 2 - 1 := by
      rw [hvdef]
      refine natDegree_sum_le_of_forall_le (Finset.range ((D + 1) / 2))
        (fun k => P.coeff (2 * k + 1) * c ^ k) (fun k hk => ?_)
      have hkD : 2 * k + 1 ≤ D := by
        simp only [Finset.mem_range] at hk; omega
      have hcoe : (P.coeff (2 * k + 1)).natDegree ≤ D - (2 * k + 1) :=
        hdeg (2 * k + 1) hkD
      have hkd : k ≤ (D - 1) / 2 := by
        simp only [Finset.mem_range] at hk; omega
      calc (P.coeff (2 * k + 1) * c ^ k).natDegree
          ≤ (P.coeff (2 * k + 1)).natDegree + (c ^ k).natDegree := natDegree_mul_le
        _ ≤ (D - (2 * k + 1)) + k * c.natDegree := add_le_add hcoe natDegree_pow_le
        _ = (D - (2 * k + 1)) + k * 3 := by rw [hc3]
        _ ≤ D + (D - 1) / 2 - 1 := by omega
    omega
  -- geometric-series reduction of powers of y: X^(2k) = (X²−C c)·geom_k + (C c)^k
  have hgeom : ∀ k : ℕ,
      (X ^ (2 * k) : Polynomial (Polynomial (ZMod p)))
        = (X ^ 2 - C c) * ∑ i ∈ Finset.range k, (X ^ 2) ^ i * (C c) ^ (k - 1 - i)
          + (C c) ^ k := by
    intro k
    have hcm : Commute (X ^ 2 - C c) (C c : Polynomial (Polynomial (ZMod p))) :=
      mul_comm _ _
    have h1 := hcm.geom_sum₂_mul_add k
    have h2 : (X ^ 2 - C c : Polynomial (Polynomial (ZMod p))) + C c = X ^ 2 := by simp
    rw [h2] at h1
    have h3 : (X ^ (2 * k) : Polynomial (Polynomial (ZMod p))) = (X ^ 2) ^ k := by
      rw [pow_mul]
    rw [h3]
    linear_combination -h1
  -- P expanded over the degree window
  have hP : P = ∑ j ∈ Finset.range (D + 1), C (P.coeff j) * X ^ j := by
    have hnd : P.natDegree ≤ D := by
      by_cases hP0 : P = 0
      · rw [hP0]; simp
      · by_contra h
        have hD : D < P.natDegree := by omega
        have hcz : P.coeff P.natDegree = 0 := hzero P.natDegree hD
        have hne : P.coeff P.natDegree ≠ 0 :=
          (Polynomial.leadingCoeff_ne_zero.mpr hP0 : Polynomial.leadingCoeff P ≠ 0)
        exact hne hcz
    exact as_sum_range_C_mul_X_pow' P (by omega)
  -- even/odd reindexing
  have hsplit_even :
      ∑ j ∈ (Finset.range (D + 1)).filter (fun j => j % 2 = 0), C (P.coeff j) * X ^ j
        = ∑ k ∈ Finset.range (D / 2 + 1), C (P.coeff (2 * k)) * (X ^ 2) ^ k := by
    apply Eq.symm
    apply Finset.sum_bij (fun (k : ℕ) _ => 2 * k)
    · intro k hk
      simp only [Finset.mem_range] at hk
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor <;> omega
    · intro k1 _ k2 _ h
      omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      use j / 2
      constructor <;> omega
    · intro k _
      rw [show (X ^ (2 * k) : Polynomial (Polynomial (ZMod p))) = (X ^ 2) ^ k by
            rw [pow_mul]]
  have hsplit_odd :
      ∑ j ∈ (Finset.range (D + 1)).filter (fun j => j % 2 = 1), C (P.coeff j) * X ^ j
        = ∑ k ∈ Finset.range ((D + 1) / 2), C (P.coeff (2 * k + 1)) * (X ^ 2) ^ k * X := by
    apply Eq.symm
    apply Finset.sum_bij (fun (k : ℕ) _ => 2 * k + 1)
    · intro k hk
      simp only [Finset.mem_range] at hk
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor <;> omega
    · intro k1 _ k2 _ h
      omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      use (j - 1) / 2
      constructor <;> omega
    · intro k _
      rw [show (X ^ (2 * k + 1) : Polynomial (Polynomial (ZMod p))) = (X ^ 2) ^ k * X by
            rw [pow_add, pow_mul, pow_one]]
      ring
  have hfilter :
      ∑ j ∈ Finset.range (D + 1), C (P.coeff j) * X ^ j
        = ∑ j ∈ (Finset.range (D + 1)).filter (fun j => j % 2 = 0), C (P.coeff j) * X ^ j
          + ∑ j ∈ (Finset.range (D + 1)).filter (fun j => j % 2 = 1), C (P.coeff j) * X ^ j := by
    have hpart : (Finset.range (D + 1)).filter (fun j => j % 2 = 0) ∪
        (Finset.range (D + 1)).filter (fun j => j % 2 = 1) = Finset.range (D + 1) := by
      ext j
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
      · intro h
        rcases Nat.mod_two_eq_zero_or_one j with h0 | h0
        · exact Or.inl ⟨h, h0⟩
        · exact Or.inr ⟨h, h0⟩
    have hdj : Disjoint
        ((Finset.range (D + 1)).filter (fun j => j % 2 = 0))
        ((Finset.range (D + 1)).filter (fun j => j % 2 = 1)) := by
      apply Finset.disjoint_left.mpr
      intro j hj1 hj2
      simp only [Finset.mem_filter] at hj1 hj2
      omega
    rw [← Finset.sum_union hdj, hpart]
  -- even part: ∑ C(coeff)·(X²)^k = (X²−C c)·∑ C(coeff)·geom_k + ∑ C(coeff)·(C c)^k
  have hEqven : (∑ k ∈ Finset.range (D / 2 + 1), C (P.coeff (2 * k)) * (X ^ 2) ^ k)
      = (X ^ 2 - C c) * ∑ k ∈ Finset.range (D / 2 + 1), C (P.coeff (2 * k)) *
            ∑ i ∈ Finset.range k, (X ^ 2) ^ i * (C c) ^ (k - 1 - i)
        + ∑ k ∈ Finset.range (D / 2 + 1), C (P.coeff (2 * k)) * (C c) ^ k := by
    calc (∑ k ∈ Finset.range (D / 2 + 1), C (P.coeff (2 * k)) * (X ^ 2) ^ k)
        = ∑ k ∈ Finset.range (D / 2 + 1), C (P.coeff (2 * k)) *
            ((X ^ 2 - C c) * ∑ i ∈ Finset.range k, (X ^ 2) ^ i * (C c) ^ (k - 1 - i)
              + (C c) ^ k) := by
            apply Finset.sum_congr rfl
            intro k _
            rw [← pow_mul, hgeom k]
      _ = ∑ k ∈ Finset.range (D / 2 + 1),
            (C (P.coeff (2 * k)) * ((X ^ 2 - C c) *
              ∑ i ∈ Finset.range k, (X ^ 2) ^ i * (C c) ^ (k - 1 - i))
              + C (P.coeff (2 * k)) * (C c) ^ k) := by
            apply Finset.sum_congr rfl; intro k _; ring
      _ = ∑ k ∈ Finset.range (D / 2 + 1), C (P.coeff (2 * k)) * ((X ^ 2 - C c) *
              ∑ i ∈ Finset.range k, (X ^ 2) ^ i * (C c) ^ (k - 1 - i))
            + ∑ k ∈ Finset.range (D / 2 + 1), C (P.coeff (2 * k)) * (C c) ^ k := by
            rw [Finset.sum_add_distrib]
      _ = (X ^ 2 - C c) * ∑ k ∈ Finset.range (D / 2 + 1), C (P.coeff (2 * k)) *
              ∑ i ∈ Finset.range k, (X ^ 2) ^ i * (C c) ^ (k - 1 - i)
            + ∑ k ∈ Finset.range (D / 2 + 1), C (P.coeff (2 * k)) * (C c) ^ k := by
            have hpull : ∑ k ∈ Finset.range (D / 2 + 1), C (P.coeff (2 * k)) * ((X ^ 2 - C c) *
                  ∑ i ∈ Finset.range k, (X ^ 2) ^ i * (C c) ^ (k - 1 - i))
                = (X ^ 2 - C c) * ∑ k ∈ Finset.range (D / 2 + 1), C (P.coeff (2 * k)) *
                    ∑ i ∈ Finset.range k, (X ^ 2) ^ i * (C c) ^ (k - 1 - i) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro k _
              ring
            rw [hpull]
  -- odd part: ∑ C(coeff)·(X²)^k·X = (X²−C c)·(∑ C(coeff)·geom_k)·X + ∑ C(coeff)·(C c)^k·X
  have hEqodd : (∑ k ∈ Finset.range ((D + 1) / 2), C (P.coeff (2 * k + 1)) * (X ^ 2) ^ k * X)
      = (X ^ 2 - C c) * (∑ k ∈ Finset.range ((D + 1) / 2), C (P.coeff (2 * k + 1)) *
            ∑ i ∈ Finset.range k, (X ^ 2) ^ i * (C c) ^ (k - 1 - i)) * X
        + ∑ k ∈ Finset.range ((D + 1) / 2), C (P.coeff (2 * k + 1)) * (C c) ^ k * X := by
    calc (∑ k ∈ Finset.range ((D + 1) / 2), C (P.coeff (2 * k + 1)) * (X ^ 2) ^ k * X)
        = ∑ k ∈ Finset.range ((D + 1) / 2),
            (C (P.coeff (2 * k + 1)) * ((X ^ 2 - C c) *
              ∑ i ∈ Finset.range k, (X ^ 2) ^ i * (C c) ^ (k - 1 - i)
              + (C c) ^ k)) * X := by
            apply Finset.sum_congr rfl
            intro k _
            rw [← pow_mul, hgeom k]
      _ = ∑ k ∈ Finset.range ((D + 1) / 2),
            ((C (P.coeff (2 * k + 1)) * ((X ^ 2 - C c) *
              ∑ i ∈ Finset.range k, (X ^ 2) ^ i * (C c) ^ (k - 1 - i))) * X
              + (C (P.coeff (2 * k + 1)) * (C c) ^ k) * X) := by
            apply Finset.sum_congr rfl; intro k _; ring
      _ = (∑ k ∈ Finset.range ((D + 1) / 2), (C (P.coeff (2 * k + 1)) * ((X ^ 2 - C c) *
              ∑ i ∈ Finset.range k, (X ^ 2) ^ i * (C c) ^ (k - 1 - i))) * X)
            + ∑ k ∈ Finset.range ((D + 1) / 2), (C (P.coeff (2 * k + 1)) * (C c) ^ k) * X := by
            rw [Finset.sum_add_distrib]
      _ = (∑ k ∈ Finset.range ((D + 1) / 2), C (P.coeff (2 * k + 1)) * ((X ^ 2 - C c) *
              ∑ i ∈ Finset.range k, (X ^ 2) ^ i * (C c) ^ (k - 1 - i))) * X
            + ∑ k ∈ Finset.range ((D + 1) / 2), C (P.coeff (2 * k + 1)) * (C c) ^ k * X := by
            rw [Finset.sum_mul]
      _ = (X ^ 2 - C c) * (∑ k ∈ Finset.range ((D + 1) / 2), C (P.coeff (2 * k + 1)) *
              ∑ i ∈ Finset.range k, (X ^ 2) ^ i * (C c) ^ (k - 1 - i)) * X
            + ∑ k ∈ Finset.range ((D + 1) / 2), C (P.coeff (2 * k + 1)) * (C c) ^ k * X := by
            have hpull : ∑ k ∈ Finset.range ((D + 1) / 2), C (P.coeff (2 * k + 1)) * ((X ^ 2 - C c) *
                  ∑ i ∈ Finset.range k, (X ^ 2) ^ i * (C c) ^ (k - 1 - i))
                = (X ^ 2 - C c) * ∑ k ∈ Finset.range ((D + 1) / 2), C (P.coeff (2 * k + 1)) *
                    ∑ i ∈ Finset.range k, (X ^ 2) ^ i * (C c) ^ (k - 1 - i) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro k _
              ring
            rw [hpull]
  -- C u and C v * X as sums over the same coefficients
  have hCu : C u = ∑ k ∈ Finset.range (D / 2 + 1), C (P.coeff (2 * k)) * (C c) ^ k := by
    simp only [u]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_mul, map_pow]
  have hCvX : C v * X = ∑ k ∈ Finset.range ((D + 1) / 2),
      C (P.coeff (2 * k + 1)) * (C c) ^ k * X := by
    simp only [v]
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_mul, map_pow]
  -- final assembly
  have hEq : P = ((∑ k ∈ Finset.range (D / 2 + 1), C (P.coeff (2 * k)) *
            ∑ i ∈ Finset.range k, (X ^ 2) ^ i * (C c) ^ (k - 1 - i))
          + (∑ k ∈ Finset.range ((D + 1) / 2), C (P.coeff (2 * k + 1)) *
            ∑ i ∈ Finset.range k, (X ^ 2) ^ i * (C c) ^ (k - 1 - i)) * X)
        * (X ^ 2 - C (curvePoly p a b)) + (C u + C v * X) := by
    calc P
        = (∑ j ∈ (Finset.range (D + 1)).filter (fun j => j % 2 = 0), C (P.coeff j) * X ^ j)
          + (∑ j ∈ (Finset.range (D + 1)).filter (fun j => j % 2 = 1), C (P.coeff j) * X ^ j) := by
            conv_lhs => rw [hP, hfilter]
      _ = (∑ k ∈ Finset.range (D / 2 + 1), C (P.coeff (2 * k)) * (X ^ 2) ^ k)
          + (∑ k ∈ Finset.range ((D + 1) / 2), C (P.coeff (2 * k + 1)) * (X ^ 2) ^ k * X) := by
            rw [hsplit_even, hsplit_odd]
      _ = ((X ^ 2 - C c) * ∑ k ∈ Finset.range (D / 2 + 1), C (P.coeff (2 * k)) *
              ∑ i ∈ Finset.range k, (X ^ 2) ^ i * (C c) ^ (k - 1 - i)
            + ∑ k ∈ Finset.range (D / 2 + 1), C (P.coeff (2 * k)) * (C c) ^ k)
          + ((X ^ 2 - C c) * (∑ k ∈ Finset.range ((D + 1) / 2), C (P.coeff (2 * k + 1)) *
              ∑ i ∈ Finset.range k, (X ^ 2) ^ i * (C c) ^ (k - 1 - i)) * X
            + ∑ k ∈ Finset.range ((D + 1) / 2), C (P.coeff (2 * k + 1)) * (C c) ^ k * X) := by
            rw [hEqven, hEqodd]
      _ = ((∑ k ∈ Finset.range (D / 2 + 1), C (P.coeff (2 * k)) *
              ∑ i ∈ Finset.range k, (X ^ 2) ^ i * (C c) ^ (k - 1 - i))
            + (∑ k ∈ Finset.range ((D + 1) / 2), C (P.coeff (2 * k + 1)) *
              ∑ i ∈ Finset.range k, (X ^ 2) ^ i * (C c) ^ (k - 1 - i)) * X)
          * (X ^ 2 - C c)
          + (∑ k ∈ Finset.range (D / 2 + 1), C (P.coeff (2 * k)) * (C c) ^ k)
          + (∑ k ∈ Finset.range ((D + 1) / 2), C (P.coeff (2 * k + 1)) * (C c) ^ k * X) := by ring
      _ = ((∑ k ∈ Finset.range (D / 2 + 1), C (P.coeff (2 * k)) *
              ∑ i ∈ Finset.range k, (X ^ 2) ^ i * (C c) ^ (k - 1 - i))
            + (∑ k ∈ Finset.range ((D + 1) / 2), C (P.coeff (2 * k + 1)) *
              ∑ i ∈ Finset.range k, (X ^ 2) ^ i * (C c) ^ (k - 1 - i)) * X)
          * (X ^ 2 - C (curvePoly p a b)) + (C u + C v * X) := by
            rw [hCu, hCvX, hcdef]
            ring
  exact ⟨hdu, hdv,
    ⟨∑ k ∈ Finset.range (D / 2 + 1),
      C (P.coeff (2 * k)) * ∑ i ∈ Finset.range k, (X ^ 2) ^ i * (C c) ^ (k - 1 - i)
    + (∑ k ∈ Finset.range ((D + 1) / 2),
      C (P.coeff (2 * k + 1)) * ∑ i ∈ Finset.range k, (X ^ 2) ^ i * (C c) ^ (k - 1 - i)) * X,
      hEq⟩⟩end CryptoLean.Polynomial.VanishingMorphism