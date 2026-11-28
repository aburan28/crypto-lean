import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.CoeffList
import Mathlib.Data.Nat.Bitwise
import CryptoLeanCore.GF2Poly

/-!
# Semantic bridge for bit-packed binary polynomials

`CryptoLeanCore.GF2Poly` represents a polynomial over `GF(2)` by the bits of a
`Nat`. This module gives that representation its Mathlib meaning. The main
reduction theorem is deliberately stated as a divisibility/congruence result:
it is valid for every fuel value, independently of whether the executable
loop has enough steps to reach the canonical remainder.
-/

namespace CryptoLean.GF2PolyBridge

open Polynomial
open CryptoLeanCore.GF2Poly

abbrev F2 := ZMod 2

def bitCoeff (b : Bool) : F2 := if b then 1 else 0

/-- The polynomial over `GF(2)` whose coefficient of `X^i` is bit `i`. -/
noncomputable def bitPoly (n : Nat) : F2[X] :=
  ∑ i ∈ Finset.range (n + 1), if n.testBit i then X ^ i else 0

theorem coeff_bitPoly (n i : Nat) :
    (bitPoly n).coeff i = bitCoeff (n.testBit i) := by
  classical
  rw [bitPoly]
  let coeffHom : F2[X] →+ F2 := {
    toFun p := p.coeff i
    map_zero' := coeff_zero i
    map_add' p q := coeff_add p q i }
  change coeffHom (∑ b ∈ Finset.range (n + 1),
    if n.testBit b then X ^ b else 0) = _
  rw [map_sum]
  by_cases hi : i < n + 1
  · rw [Finset.sum_eq_single i]
    · by_cases hbit : n.testBit i <;> simp [coeffHom, hbit, bitCoeff]
    · intro b hb hbi
      have hib : i ≠ b := Ne.symm hbi
      by_cases hbit : n.testBit b <;> simp [coeffHom, hbit, hib]
    · simp [hi]
  · have hni : n.testBit i = false := by
      apply Nat.testBit_eq_false_of_lt
      exact lt_trans (by omega) Nat.lt_two_pow_self
    rw [Finset.sum_eq_zero]
    · simp [bitCoeff, hni]
    · intro b hb
      have hbi : b ≠ i := by
        intro h
        subst b
        exact hi (Finset.mem_range.mp hb)
      have hib : i ≠ b := Ne.symm hbi
      by_cases hbit : n.testBit b <;> simp [coeffHom, hbit, hib]

theorem bitCoeff_xor (a b : Bool) :
    bitCoeff (a ^^ b) = bitCoeff a + bitCoeff b := by
  cases a <;> cases b <;> decide

theorem bitPoly_xor (a b : Nat) :
    bitPoly (a ^^^ b) = bitPoly a + bitPoly b := by
  ext i
  simp only [coeff_add, coeff_bitPoly, Nat.testBit_xor, bitCoeff_xor]

theorem bitPoly_shiftLeft (a i : Nat) :
    bitPoly (a <<< i) = X ^ i * bitPoly a := by
  ext j
  rw [coeff_bitPoly, Nat.testBit_shiftLeft, coeff_X_pow_mul', coeff_bitPoly]
  by_cases hji : i ≤ j
  · simp [hji]
  · simp [hji, bitCoeff]

theorem bitPoly_zero : bitPoly 0 = 0 := by
  ext i
  simp [coeff_bitPoly, bitCoeff]

theorem bitPoly_bit (b : Bool) (n : Nat) :
    bitPoly (Nat.bit b n) = C (bitCoeff b) + X * bitPoly n := by
  ext i
  cases i with
  | zero =>
      rw [coeff_bitPoly, Nat.testBit_bit_zero]
      rw [coeff_add, coeff_C_zero]
      simp [bitCoeff]
  | succ i =>
      rw [coeff_bitPoly, Nat.testBit_bit_succ]
      rw [coeff_add, coeff_C, coeff_X_mul]
      simp [coeff_bitPoly, bitCoeff]

theorem bitPoly_one : bitPoly 1 = 1 := by
  rw [show 1 = Nat.bit true 0 by rfl, bitPoly_bit, bitPoly_zero]
  simp [bitCoeff]

/-- Carry-less multiplication of bit patterns agrees with multiplication in
`F₂[X]` whenever the explicit fuel consumes every bit of the second input. -/
theorem bitPoly_mulFuel (fuel a b : Nat) (hb : b < 2 ^ fuel) :
    bitPoly (mulFuel fuel a b) = bitPoly a * bitPoly b := by
  induction fuel generalizing a b with
  | zero =>
      have hb0 : b = 0 := by simpa using hb
      subst b
      simp [mulFuel, bitPoly_zero]
  | succ fuel ih =>
      have htail : b >>> 1 < 2 ^ fuel := by
        have hb' : Nat.bit (b.testBit 0) (b >>> 1) < 2 ^ (fuel + 1) := by
          simpa only [b.bit_testBit_zero_shiftRight_one] using hb
        exact Nat.bit_lt_two_pow_succ_iff.mp hb'
      rw [mulFuel, bitPoly_xor, ih (a := a <<< 1) (b := b >>> 1) htail,
        bitPoly_shiftLeft]
      rw [show bitPoly b = C (bitCoeff (b.testBit 0)) + X * bitPoly (b >>> 1) by
        conv_lhs => rw [← b.bit_testBit_zero_shiftRight_one]
        exact bitPoly_bit _ _]
      by_cases hbit : b % 2 = 1
      · have htest : b.testBit 0 = true := Nat.mod_two_eq_one_iff_testBit_zero.mp hbit
        rw [if_pos hbit, htest]
        simp [bitCoeff]
        ring
      · have htest : b.testBit 0 = false := by
          apply Bool.eq_false_of_not_eq_true
          intro ht
          exact hbit (Nat.mod_two_eq_one_iff_testBit_zero.mpr ht)
        rw [if_neg hbit, htest]
        simp [bitCoeff, bitPoly_zero]
        ring

/-- The fuel chosen by `mul` consumes every bit, so executable carry-less
multiplication has its expected polynomial semantics. -/
theorem bitPoly_mul (a b : Nat) :
    bitPoly (mul a b) = bitPoly a * bitPoly b := by
  unfold mul
  exact bitPoly_mulFuel (b.log2 + 1) a b Nat.lt_log2_self

theorem bitPoly_modStep_dvd (a modulus : Nat) :
    bitPoly modulus ∣ bitPoly (modStep a modulus) - bitPoly a := by
  unfold modStep
  split_ifs with h
  · rw [bitPoly_xor, bitPoly_shiftLeft]
    use X ^ (a.log2 - modulus.log2)
    ring
  · simp

theorem bitPoly_modFuel_dvd (fuel a modulus : Nat) :
    bitPoly modulus ∣ bitPoly (modFuel fuel a modulus) - bitPoly a := by
  induction fuel generalizing a with
  | zero => simp [modFuel]
  | succ fuel ih =>
      unfold modFuel
      have htail := ih (modStep a modulus)
      have hstep := bitPoly_modStep_dvd a modulus
      convert htail.add hstep using 1 <;> ring

theorem bitPoly_mod_dvd (a modulus : Nat) :
    bitPoly modulus ∣ bitPoly (mod a modulus) - bitPoly a := by
  simpa only [mod] using bitPoly_modFuel_dvd 130 a modulus

end CryptoLean.GF2PolyBridge
