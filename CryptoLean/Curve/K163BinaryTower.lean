import Mathlib.FieldTheory.Finite.Extension
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.ComputeDegree
import Mathlib.Data.Nat.Bits
import Mathlib.Data.List.OfFn
import Mathlib.RingTheory.Polynomial.Tower

open Polynomial

/-!
# The retained K-163 binary tower

The checker interprets the low coefficients of a monic binary polynomial as a
natural-number bitmask. Each Horner reduction step agrees with polynomial
evaluation at a root of the modulus. Lean checks the concrete Frobenius
residues by kernel reduction.
-/

namespace CryptoLean.Curve.K163BinaryTower

def bitsEval {R : Type*} [Ring R] (x : R) : List Bool → R
  | [] => 0
  | b :: l => (if b then 1 else 0) + x * bitsEval x l

theorem map_bitsEval {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (x : R) (l : List Bool) :
    f (bitsEval x l) = bitsEval (f x) l := by
  induction l with
  | nil => simp [bitsEval]
  | cons b l ih =>
    cases b <;> simp [bitsEval, ih]

theorem bitsEval_append {R : Type*} [CommRing R] (x : R) (l m : List Bool) :
    bitsEval x (l ++ m) = bitsEval x l + x ^ l.length * bitsEval x m := by
  induction l with
  | nil => simp [bitsEval]
  | cons b l ih =>
    simp only [List.cons_append, bitsEval, ih, List.length_cons, pow_succ]
    ring

def bitsXor : List Bool → List Bool → List Bool
  | [], m => m
  | l, [] => l
  | b :: l, c :: m => (b ^^ c) :: bitsXor l m

theorem bitsEval_xor {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    (x : R) (l m : List Bool) :
    bitsEval x (bitsXor l m) = bitsEval x l + bitsEval x m := by
  induction l generalizing m with
  | nil => simp [bitsXor, bitsEval]
  | cons b l ih =>
    cases m with
    | nil => simp [bitsXor, bitsEval]
    | cons c m =>
      have h11 : (1 : R) + 1 = 0 := by rwa [one_add_one_eq_two]
      have h₁ (a b : R) : (1 + a) + (1 + b) = a + b := by
        rw [add_add_add_comm, h11, zero_add]
      cases b <;> cases c <;>
        simp [bitsXor, bitsEval, ih, h₁, mul_add] <;> ring

theorem bitsEval_replicate_false {R : Type*} [Ring R] (x : R) (n : ℕ) :
    bitsEval x (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, bitsEval, ih]

def decodeNat (n a : ℕ) : List Bool := List.ofFn (fun i : Fin n => a.testBit i)

theorem decodeNat_zero (n : ℕ) : decodeNat n 0 = List.replicate n false := by
  simp [decodeNat, Nat.zero_testBit]

theorem decodeNat_bit (n : ℕ) (b : Bool) (a : ℕ) :
    decodeNat (n + 1) (Nat.bit b a) = b :: decodeNat n a := by
  rw [decodeNat, List.ofFn_succ, decodeNat]
  simp [Nat.testBit_bit_succ]

theorem decodeNat_last (n a : ℕ) :
    decodeNat (n + 1) a = decodeNat n a ++ [a.testBit n] := by
  rw [decodeNat, List.ofFn_succ_last, decodeNat]
  rfl

theorem decodeNat_xor (n a b : ℕ) :
    decodeNat n (a ^^^ b) = bitsXor (decodeNat n a) (decodeNat n b) := by
  induction n generalizing a b with
  | zero => simp [decodeNat, bitsXor]
  | succ n ih =>
    conv_lhs => rw [← Nat.bit_testBit_zero_shiftRight_one (a ^^^ b), decodeNat_bit]
    rw [show decodeNat (n + 1) a = a.testBit 0 :: decodeNat n (a >>> 1) by
      conv_lhs => rw [← Nat.bit_testBit_zero_shiftRight_one a, decodeNat_bit]]
    rw [show decodeNat (n + 1) b = b.testBit 0 :: decodeNat n (b >>> 1) by
      conv_lhs => rw [← Nat.bit_testBit_zero_shiftRight_one b, decodeNat_bit]]
    rw [bitsXor, ← ih, Nat.testBit_xor, Nat.shiftRight_xor_distrib]

theorem decodeNat_mod (n a : ℕ) : decodeNat n (a % 2 ^ n) = decodeNat n a := by
  unfold decodeNat
  congr 1
  funext i
  simp [Nat.testBit_mod_two_pow, i.isLt]

/-- Add a low bit after multiplying by the indeterminate, then reduce by the modulus. -/
def natReduceStep (n mask : ℕ) (b : Bool) (r : ℕ) : ℕ :=
  let a := Nat.bit b r
  if a.testBit n then (a ^^^ mask) % 2 ^ n else a

theorem bitsEval_natReduceStep {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    (x : R) (n mask : ℕ) (b : Bool) (r : ℕ)
    (h : bitsEval x (decodeNat n mask ++ [true]) = 0) :
    bitsEval x (decodeNat n (natReduceStep n mask b r)) =
      (if b then 1 else 0) + x * bitsEval x (decodeNat n r) := by
  have hpow : x ^ n = bitsEval x (decodeNat n mask) := by
    rw [bitsEval_append] at h
    have hsum : bitsEval x (decodeNat n mask) + bitsEval x (decodeNat n mask) = 0 := by
      rw [← two_mul, h2, zero_mul]
    have h' : bitsEval x (decodeNat n mask) + x ^ n = 0 := by
      simpa [bitsEval, decodeNat, List.length_ofFn] using h
    exact add_left_cancel (h'.trans hsum.symm)
  have hs := congrArg (bitsEval x) (decodeNat_last n (Nat.bit b r))
  rw [decodeNat_bit, bitsEval, bitsEval_append] at hs
  have hlen : (decodeNat n (Nat.bit b r)).length = n := List.length_ofFn
  rw [hlen, hpow] at hs
  unfold natReduceStep
  simp only
  cases hb : (Nat.bit b r).testBit n
  · simpa [hb, bitsEval] using hs.symm
  · simpa [hb, bitsEval, decodeNat_mod, decodeNat_xor, bitsEval_xor h2] using hs.symm

def natSquareMod (n mask : ℕ) (a : ℕ) : ℕ :=
  (decodeNat n a).foldr (fun b r => natReduceStep n mask b (natReduceStep n mask false r)) 0

theorem bitsEval_natSquareMod {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    (x : R) (n mask a : ℕ) (h : bitsEval x (decodeNat n mask ++ [true]) = 0) :
    bitsEval x (decodeNat n (natSquareMod n mask a)) = bitsEval x (decodeNat n a) ^ 2 := by
  unfold natSquareMod
  generalize decodeNat n a = l
  induction l with
  | nil => simp [decodeNat_zero, bitsEval_replicate_false, bitsEval]
  | cons b l ih =>
    simp only [List.foldr_cons]
    rw [bitsEval_natReduceStep h2 x n mask _ _ h, bitsEval_natReduceStep h2 x n mask _ _ h, ih]
    cases b <;> simp [bitsEval, add_sq, h2] <;> ring

/-- Carryless multiplication followed by reduction modulo the binary field polynomial. -/
def natMulMod (n mask : ℕ) (a b : ℕ) : ℕ :=
  (decodeNat n a).foldr (fun bit r =>
    let xr := natReduceStep n mask false r
    if bit then xr ^^^ b else xr) 0

theorem bitsEval_natMulMod {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    (x : R) (n mask a b : ℕ) (h : bitsEval x (decodeNat n mask ++ [true]) = 0) :
    bitsEval x (decodeNat n (natMulMod n mask a b)) =
      bitsEval x (decodeNat n a) * bitsEval x (decodeNat n b) := by
  unfold natMulMod
  generalize decodeNat n a = l
  induction l with
  | nil => simp [decodeNat_zero, bitsEval_replicate_false, bitsEval]
  | cons bit l ih =>
    simp only [List.foldr_cons]
    cases bit
    · simp only [Bool.false_eq_true, ite_false]
      rw [bitsEval_natReduceStep h2 x n mask _ _ h, ih]
      simp [bitsEval]
      ring
    · simp only [ite_true]
      rw [decodeNat_xor, bitsEval_xor h2,
        bitsEval_natReduceStep h2 x n mask _ _ h, ih]
      simp [bitsEval]
      ring

def natFrob (n mask : ℕ) (k : ℕ) : ℕ := (natSquareMod n mask)^[k] 2

theorem decodeNat_X (n : ℕ) :
    decodeNat (n + 2) 2 = [false, true] ++ List.replicate n false := by
  change decodeNat (n + 1 + 1) (Nat.bit false (Nat.bit true 0)) = _
  rw [decodeNat_bit, decodeNat_bit, decodeNat_zero]
  rfl

theorem bitsEval_natFrob {R : Type*} [CommRing R] (h2 : (2 : R) = 0)
    (x : R) (n mask : ℕ) (hn : 2 ≤ n)
    (h : bitsEval x (decodeNat n mask ++ [true]) = 0) (k : ℕ) :
    bitsEval x (decodeNat n (natFrob n mask k)) = x ^ 2 ^ k := by
  induction k with
  | zero =>
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [natFrob, Function.iterate_zero_apply, Nat.add_comm 2, decodeNat_X]
    simp [bitsEval_replicate_false, bitsEval]
  | succ k ih =>
    rw [natFrob, Function.iterate_succ_apply', ← natFrob, bitsEval_natSquareMod h2 x n mask _ h,
      ih, pow_succ (2 : ℕ), pow_mul]

abbrev F2 := ZMod 2
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

noncomputable def bitsPoly : List Bool → F2[X] := bitsEval X

theorem divides_frob_sub_remainder (n mask : ℕ) (hn : 2 ≤ n) (k : ℕ) :
    bitsPoly (decodeNat n mask ++ [true]) ∣ (X ^ 2 ^ k - bitsPoly (decodeNat n (natFrob n mask k))) := by
  let f := bitsPoly (decodeNat n mask ++ [true])
  let ϕ := AdjoinRoot.mk f
  let x := AdjoinRoot.root f
  have h2 : (2 : AdjoinRoot f) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg ϕ (CharTwo.two_eq_zero : (2 : F2[X]) = 0)
  have hf : bitsEval x (decodeNat n mask ++ [true]) = 0 :=
    (map_bitsEval ϕ X _).symm.trans AdjoinRoot.mk_self
  apply (AdjoinRoot.mk_eq_zero).1
  change ϕ (X ^ 2 ^ k - bitsPoly (decodeNat n (natFrob n mask k))) = 0
  rw [map_sub, map_pow]
  change x ^ 2 ^ k - ϕ (bitsEval X (decodeNat n (natFrob n mask k))) = 0
  rw [map_bitsEval]
  change x ^ 2 ^ k - bitsEval x (decodeNat n (natFrob n mask k)) = 0
  rw [bitsEval_natFrob h2 x n mask hn hf, sub_self]

theorem isCoprime_frob_of_explicit_remainder (n mask : ℕ) (hn : 2 ≤ n) (k : ℕ)
    (h : IsCoprime (bitsPoly (decodeNat n mask ++ [true]))
      (bitsPoly (decodeNat n (natFrob n mask k)) - X)) :
    IsCoprime (bitsPoly (decodeNat n mask ++ [true])) (X ^ 2 ^ k - X) := by
  obtain ⟨s, hs⟩ := divides_frob_sub_remainder n mask hn k
  have hrewrite : (X : F2[X]) ^ 2 ^ k - X =
      (bitsPoly (decodeNat n (natFrob n mask k)) - X) + s * bitsPoly (decodeNat n mask ++ [true]) := by
    rw [mul_comm s, ← hs]
    ring
  rw [hrewrite]
  exact h.add_mul_right_right s

/-- A Frobenius cycle and coprimality checks exclude all proper irreducible factors. -/
theorem irreducible_of_frob (f : F2[X]) (hpos : 0 < f.natDegree)
    (hcycle : f ∣ X ^ 2 ^ f.natDegree - X)
    (hchecks : ∀ d : ℕ, 0 < d → d ∣ f.natDegree → d < f.natDegree →
      ∃ m : ℕ, d ∣ m ∧ IsCoprime f (X ^ 2 ^ m - X)) :
    Irreducible f := by
  obtain ⟨g, hg, hgf⟩ := exists_irreducible_of_natDegree_pos hpos
  have hdvd : g.natDegree ∣ f.natDegree := by
    apply hg.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X
    simpa only [Nat.card_zmod] using dvd_trans hgf hcycle
  have hle : f.natDegree ≤ g.natDegree := by
    by_contra! hl
    obtain ⟨m, hm, hc⟩ := hchecks g.natDegree hg.natDegree_pos hdvd hl
    have hgm : g ∣ X ^ 2 ^ m - X := by
      simpa only [Nat.card_zmod] using (hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X).1 hm
    exact hg.not_isUnit (hc.isUnit_of_dvd' hgf hgm)
  exact (associated_of_dvd_of_natDegree_le hgf
    (fun hz => by simp [hz] at hpos) hle).irreducible hg

theorem divides_frob_sub_X_of_check (n mask k : ℕ) (hn : 2 ≤ n)
    (h : natFrob n mask k = 2) :
    bitsPoly (decodeNat n mask ++ [true]) ∣ (X ^ 2 ^ k - X) := by
  have hX : bitsPoly (decodeNat n 2) = X := by
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm 2, decodeNat_X]
    simp [bitsPoly, bitsEval, bitsEval_replicate_false]
  simpa only [h, hX] using divides_frob_sub_remainder n mask hn k

/-- Binary polynomial returned by PARI 2.17 `lift(ffinit(2,20,u))`. -/
noncomputable def p20 : F2[X] :=
  X ^ 20 + X ^ 17 + X ^ 16 + X ^ 12 + X ^ 9 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + 1

theorem p20_eq_bitsPoly : p20 = bitsPoly (decodeNat 20 201341 ++ [true]) := by
  have h : decodeNat 20 201341 =
      [true, false, true, true, true, true, true, false, false, true,
        false, false, true, false, false, false, true, true, false, false] := by
    decide +kernel
  rw [h]
  simp [p20, bitsPoly, bitsEval]
  ring

theorem natDegree_p20 : p20.natDegree = 20 := by
  unfold p20
  compute_degree <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem p20_cycle : p20 ∣ X ^ 2 ^ 20 - X := by
  rw [p20_eq_bitsPoly]
  exact divides_frob_sub_X_of_check 20 201341 20 (by decide) (by decide +kernel)

theorem p20_coprime_4 : IsCoprime p20 (X ^ 2 ^ 4 - X) := by
  rw [p20_eq_bitsPoly]
  apply isCoprime_frob_of_explicit_remainder _ _ (by decide)
  rw [← p20_eq_bitsPoly]
  have h : natFrob 20 201341 4 = 2 ^ 16 := by decide +kernel
  rw [h]
  have hbits : decodeNat 20 (2 ^ 16) =
      List.replicate 16 false ++ [true] ++ List.replicate 3 false := by
    decide +kernel
  have hrem : bitsPoly (decodeNat 20 (2 ^ 16)) = X ^ 16 := by
    rw [hbits, bitsPoly, bitsEval_append, bitsEval_replicate_false]
    simp [bitsEval]
    ring
  rw [hrem]
  refine ⟨X ^ 12 + X ^ 9 + X ^ 8 + X ^ 6 + X ^ 3 + X ^ 2 + 1, X ^ 16 + X ^ 4, ?_⟩
  unfold p20
  have h2 : (2 : F2[X]) = 0 := CharTwo.two_eq_zero
  have h_even {n : ℕ} (hn : n % 2 = 0) : (n : F2[X]) = 0 := by
    rw [CharP.cast_eq_mod (R := F2[X]) (p := 2), hn, Nat.cast_zero]
  have h4 : (4 : F2[X]) = 0 := h_even (n := 4) (by decide)
  have h6 : (6 : F2[X]) = 0 := h_even (n := 6) (by decide)
  ring_nf
  simp [h2, h4, h6]

set_option maxRecDepth 10000 in
theorem p20_coprime_10 : IsCoprime p20 (X ^ 2 ^ 10 - X) := by
  rw [p20_eq_bitsPoly]
  apply isCoprime_frob_of_explicit_remainder _ _ (by decide)
  have h : natFrob 20 201341 10 = 3 := by decide +kernel
  rw [h]
  have hbits : decodeNat 20 3 = [true, true] ++ List.replicate 18 false := by
    decide +kernel
  have hrem : bitsPoly (decodeNat 20 3) - X = 1 := by
    rw [hbits, bitsPoly, bitsEval_append, bitsEval_replicate_false]
    simp [bitsEval]
  rw [hrem]
  exact isCoprime_one_right

theorem irreducible_p20 : Irreducible p20 := by
  apply irreducible_of_frob p20
  · rw [natDegree_p20]
    decide
  · rw [natDegree_p20]
    exact p20_cycle
  · rw [natDegree_p20]
    intro d hpos hdvd hlt
    have hd : d ∣ 4 ∨ d ∣ 10 := by
      interval_cases d <;> first | exact (by decide) | contradiction
    rcases hd with hd | hd
    · exact ⟨4, hd, p20_coprime_4⟩
    · exact ⟨10, hd, p20_coprime_10⟩

/-- NIST sect163k1 binary field modulus. -/
noncomputable def p163 : F2[X] := X ^ 163 + X ^ 7 + X ^ 6 + X ^ 3 + 1

set_option maxRecDepth 10000 in
theorem p163_eq_bitsPoly : p163 = bitsPoly (decodeNat 163 201 ++ [true]) := by
  have h : decodeNat 163 201 =
      [true, false, false, true, false, false, true, true] ++ List.replicate 155 false := by
    decide +kernel
  rw [h, bitsPoly, List.append_assoc, bitsEval_append]
  have hD : bitsEval (X : F2[X]) (List.replicate 155 false ++ [true]) = X ^ 155 := by
    rw [bitsEval_append, bitsEval_replicate_false, List.length_replicate]
    simp [bitsEval]
  have hL : bitsEval (X : F2[X]) [true, false, false, true, false, false, true, true] =
      X ^ 7 + X ^ 6 + X ^ 3 + 1 := by
    simp [bitsEval]
    ring
  rw [hD, hL, ← pow_add]
  change p163 = (X ^ 7 + X ^ 6 + X ^ 3 + 1) + X ^ 163
  unfold p163
  ac_rfl

theorem natDegree_p163 : p163.natDegree = 163 := by
  unfold p163
  compute_degree <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem p163_cycle : p163 ∣ X ^ 2 ^ 163 - X := by
  rw [p163_eq_bitsPoly]
  exact divides_frob_sub_X_of_check 163 201 163 (by decide) (by decide +kernel)

theorem isCoprime_X_sub_C_of_eval_one {p : F2[X]} {a : F2}
    (h : p.eval a = 1) : IsCoprime p (X - C a) := by
  obtain ⟨q, hq⟩ := X_sub_C_dvd_sub_C_eval (p := p) (a := a)
  obtain hp := sub_eq_iff_eq_add.mp (by simpa only [h, C_1] using hq :
    p - 1 = (X - C a) * q)
  rw [hp, add_comm]
  exact isCoprime_one_left.add_mul_left_left q

theorem eval_four_powers (m n k l : ℕ) (a : F2) :
    (X ^ m + X ^ n + X ^ k + X ^ l + 1 : F2[X]).eval a =
      a ^ m + a ^ n + a ^ k + a ^ l + 1 := by
  simp only [eval_add, eval_pow, eval_X, eval_one]

set_option maxRecDepth 10000 in
theorem p163_coprime_1 : IsCoprime p163 (X ^ 2 ^ 1 - X) := by
  have he0 : p163.eval 0 = 1 :=
    (eval_four_powers 163 7 6 3 0).trans (by decide +kernel)
  have he1 : p163.eval 1 = 1 :=
    (eval_four_powers 163 7 6 3 1).trans (by decide +kernel)
  have hp0 : IsCoprime p163 X := by
    simpa using isCoprime_X_sub_C_of_eval_one
      (p := p163) (a := (0 : F2)) he0
  have hp1 : IsCoprime p163 (X - 1) := by
    simpa using isCoprime_X_sub_C_of_eval_one
      (p := p163) (a := (1 : F2)) he1
  rw [pow_one, pow_two, ← mul_sub_one]
  exact hp0.mul_right hp1

set_option maxRecDepth 10000 in
theorem irreducible_p163 : Irreducible p163 := by
  apply irreducible_of_frob p163
  · rw [natDegree_p163]
    decide
  · rw [natDegree_p163]
    exact p163_cycle
  · rw [natDegree_p163]
    intro d _ hdvd hlt
    have hprime : Nat.Prime 163 := by decide
    rcases (Nat.dvd_prime hprime).mp hdvd with hd | hd
    · exact ⟨1, hd ▸ dvd_rfl, p163_coprime_1⟩
    · omega

theorem irreducible_map_of_coprime_finrank
    {K L : Type*} [Field K] [Field L] [Algebra K L] {p : K[X]}
    (hp : Irreducible p) (hcop : p.natDegree.Coprime (Module.finrank K L)) :
    Irreducible (p.map (algebraMap K L)) := by
  let f := p.map (algebraMap K L)
  have hf : f.natDegree = p.natDegree := p.natDegree_map _
  have hfpos : 0 < f.natDegree := hf.symm ▸ hp.natDegree_pos
  obtain ⟨q, hq, hqf⟩ := exists_irreducible_of_natDegree_pos hfpos
  let _ : Fact (Irreducible q) := ⟨hq⟩
  let x := AdjoinRoot.root q
  have hfx : aeval x f = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
    exact hqf
  have hpx : aeval x p = 0 := (aeval_map_algebraMap L x p).symm.trans hfx
  have hx : IsIntegral K x := by
    rw [← minpoly.ne_zero_iff, ← minpoly.eq_of_irreducible hp hpx]
    exact mul_ne_zero hp.ne_zero (C_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hp.ne_zero)))
  have hpdeg : p.natDegree = (minpoly K x).natDegree := by
    nth_rw 1 [minpoly.Irreducible.eq_minpoly hp hpx]
    exact natDegree_C_mul (leadingCoeff_ne_zero.mpr hp.ne_zero)
  have hqdeg : Module.finrank L (AdjoinRoot q) = q.natDegree :=
    finrank_quotient_span_eq_natDegree
  have hdvd : p.natDegree ∣ Module.finrank K L * q.natDegree := by
    rw [← hqdeg, Module.finrank_mul_finrank, hpdeg]
    exact minpoly.degree_dvd hx
  exact (associated_of_dvd_of_natDegree_le hqf
    (fun h => hfpos.ne' (h ▸ natDegree_zero))
    (hf ▸ Nat.le_of_dvd hq.natDegree_pos (hcop.dvd_of_dvd_mul_left hdvd))).irreducible hq

theorem irreducible_p20_galoisField :
    Irreducible (p20.map (algebraMap F2 (GaloisField 2 163))) := by
  apply irreducible_map_of_coprime_finrank (K := F2) (L := GaloisField 2 163) irreducible_p20
  rw [natDegree_p20, GaloisField.finrank 2 (by decide)]
  decide

instance p163_irreducible_fact : Fact (Irreducible p163) := ⟨irreducible_p163⟩

theorem irreducible_p20_adjoinRoot :
    Irreducible (p20.map (algebraMap F2 (AdjoinRoot p163))) := by
  apply irreducible_map_of_coprime_finrank (K := F2) (L := AdjoinRoot p163) irreducible_p20
  change p20.natDegree.Coprime (Module.finrank F2 (F2[X] ⧸ Ideal.span {p163}))
  rw [natDegree_p20, finrank_quotient_span_eq_natDegree, natDegree_p163]
  decide

noncomputable abbrev K163BaseField := AdjoinRoot p163

instance p20_K163BaseField_irreducible_fact :
    Fact (Irreducible (p20.map (algebraMap F2 K163BaseField))) :=
  ⟨irreducible_p20_adjoinRoot⟩

noncomputable abbrev K163TowerField :=
  AdjoinRoot (p20.map (algebraMap F2 K163BaseField))

theorem finrank_F2_K163BaseField : Module.finrank F2 K163BaseField = 163 := by
  change Module.finrank F2 (F2[X] ⧸ Ideal.span {p163}) = 163
  rw [finrank_quotient_span_eq_natDegree, natDegree_p163]

theorem finrank_K163BaseField_K163TowerField :
    Module.finrank K163BaseField K163TowerField = 20 := by
  change Module.finrank K163BaseField
    (K163BaseField[X] ⧸ Ideal.span {p20.map (algebraMap F2 K163BaseField)}) = 20
  rw [finrank_quotient_span_eq_natDegree, p20.natDegree_map, natDegree_p20]

theorem finrank_F2_K163TowerField : Module.finrank F2 K163TowerField = 3260 := by
  rw [← Module.finrank_mul_finrank F2 K163BaseField K163TowerField,
    finrank_F2_K163BaseField, finrank_K163BaseField_K163TowerField]

theorem natCard_K163TowerField : Nat.card K163TowerField = 2 ^ 3260 := by
  letI : Module.Finite F2 K163BaseField :=
    Module.finite_of_finrank_pos (finrank_F2_K163BaseField ▸ by decide)
  letI : Module.Finite K163BaseField K163TowerField :=
    Module.finite_of_finrank_pos (finrank_K163BaseField_K163TowerField ▸ by decide)
  letI : Module.Finite F2 K163TowerField :=
    Module.Finite.trans K163BaseField K163TowerField
  rw [Module.natCard_eq_pow_finrank (K := F2), Nat.card_zmod,
    finrank_F2_K163TowerField]

#print axioms irreducible_p20
#print axioms irreducible_p163
#print axioms irreducible_p20_galoisField
#print axioms irreducible_p20_adjoinRoot
#print axioms finrank_F2_K163TowerField
#print axioms natCard_K163TowerField

end CryptoLean.Curve.K163BinaryTower
