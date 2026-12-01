import CryptoLean.Curve.K163BinaryTower

open Polynomial
open CryptoLean.Curve.K163BinaryTower

namespace CryptoLean.Curve.K163RetainedWitness

noncomputable def baseFromNat (a : ℕ) : K163BaseField :=
  AdjoinRoot.mk p163 (bitsPoly (decodeNat 163 a))

set_option maxRecDepth 100000 in
theorem baseFromNat_xor (a b : ℕ) :
    baseFromNat (a ^^^ b) = baseFromNat a + baseFromNat b := by
  unfold baseFromNat bitsPoly
  rw [decodeNat_xor, bitsEval_xor (CharTwo.two_eq_zero : (2 : F2[X]) = 0)]
  exact map_add (AdjoinRoot.mk p163) _ _

private theorem p163_bits_at_root :
    bitsEval (AdjoinRoot.root p163) (decodeNat 163 201 ++ [true]) = 0 := by
  change bitsEval ((AdjoinRoot.mk p163) X) (decodeNat 163 201 ++ [true]) = 0
  rw [← map_bitsEval (AdjoinRoot.mk p163) X]
  change (AdjoinRoot.mk p163) (bitsPoly (decodeNat 163 201 ++ [true])) = 0
  rw [← p163_eq_bitsPoly]
  exact AdjoinRoot.mk_self

private theorem two_eq_zero_at_p163_root : (2 : K163BaseField) = 0 := by
  simpa only [map_ofNat, map_zero] using
    congrArg (AdjoinRoot.mk p163) (CharTwo.two_eq_zero : (2 : F2[X]) = 0)

theorem baseFromNat_square (a : ℕ) :
    baseFromNat (natSquareMod 163 201 a) = baseFromNat a ^ 2 := by
  unfold baseFromNat bitsPoly
  rw [map_bitsEval, map_bitsEval]
  exact bitsEval_natSquareMod two_eq_zero_at_p163_root (AdjoinRoot.root p163)
    163 201 a p163_bits_at_root

theorem baseFromNat_mul (a b : ℕ) :
    baseFromNat (natMulMod 163 201 a b) = baseFromNat a * baseFromNat b := by
  unfold baseFromNat bitsPoly
  rw [map_bitsEval, map_bitsEval, map_bitsEval]
  exact bitsEval_natMulMod two_eq_zero_at_p163_root (AdjoinRoot.root p163)
    163 201 a b p163_bits_at_root

theorem natDegree_bitsEval_cons_le (b : Bool) (l : List Bool) :
    (bitsEval (X : F2[X]) (b :: l)).natDegree ≤ l.length := by
  induction l generalizing b with
  | nil => cases b <;> simp [bitsEval]
  | cons c l ih =>
    change ((if b then (1 : F2[X]) else 0) + X * bitsEval X (c :: l)).natDegree ≤ l.length + 1
    apply le_trans (natDegree_add_le _ _)
    apply max_le
    · cases b <;> simp
    · apply le_trans natDegree_mul_le
      rw [natDegree_X]
      simpa only [Nat.add_comm] using Nat.add_le_add_right (ih c) 1

theorem baseFromNat_first_ne_zero :
    baseFromNat 8416914329311737206877341783647981268260531216998 ≠ 0 := by
  unfold baseFromNat
  apply AdjoinRoot.mk_eq_zero.not.mpr
  apply not_dvd_of_natDegree_lt
  · intro h
    have hc := congrArg (fun f : F2[X] => f.coeff 1) h
    have ha : 8416914329311737206877341783647981268260531216998 =
        Nat.bit false (Nat.bit true
          (8416914329311737206877341783647981268260531216998 >>> 2)) := by
      decide +kernel
    rw [ha, show 163 = 162 + 1 by decide, decodeNat_bit,
      show 162 = 161 + 1 by decide, decodeNat_bit] at hc
    simp [bitsPoly, bitsEval] at hc
  · apply lt_of_le_of_lt (natDegree_bitsEval_cons_le false _)
    rw [natDegree_p163]
    decide +kernel

/-- Exact low-to-high coefficients retained by the independent GP verifier. -/
def witnessCoefficientNats : Fin 20 → ℕ := ![
  8416914329311737206877341783647981268260531216998,
  10387836817098093773703417770172075822643813861483,
  11141751882429427672694856431327970270832357091156,
  8580726175355152578781285989030698227137619552212,
  10166214974330763067438780031962548728573764715051,
  3445126340816646533179104493833292689181909409927,
  3010815635619347532580045553766513295665545658348,
  8249342885619861820175312382546199363447643451311,
  4563313416945655303543230130341618123253862730075,
  9647461779805602444999938575222316455808143316622,
  1216081951483248905271941039956883284365440135780,
  3007569193289768688471509781097639851036002275758,
  6606036553356497149109090861104326406394417533069,
  7807657772775863131863758555036966454234684883664,
  3875172395631038601668517690519297787085992693597,
  8296325341989476682811920611923134299020274064843,
  1294569333446305620282170578782555557388868160564,
  1776719410388431020004287143865544296632087815454,
  7463206397965831487018630427914793380857945424932,
  10132638735371964362345638452223886397397956765823]

noncomputable def witnessBaseCoefficient (i : Fin 20) : K163BaseField :=
  baseFromNat (witnessCoefficientNats i)

noncomputable def retainedXPoly : K163BaseField[X] :=
  ∑ i : Fin 20, C (witnessBaseCoefficient i) * X ^ (i : ℕ)

noncomputable def retainedX : K163TowerField :=
  AdjoinRoot.mk (p20.map (algebraMap F2 K163BaseField)) retainedXPoly

set_option maxRecDepth 10000 in
theorem retainedXPoly_ne_zero : retainedXPoly ≠ 0 := by
  intro h
  have hc := congrArg (fun f : K163BaseField[X] => f.coeff 0) h
  have hfirst : witnessBaseCoefficient 0 ≠ 0 := by
    simpa [witnessBaseCoefficient, witnessCoefficientNats] using baseFromNat_first_ne_zero
  apply hfirst
  simpa [retainedXPoly, Fin.sum_univ_succ] using hc

theorem retainedXPoly_natDegree_lt : retainedXPoly.natDegree < 20 := by
  apply lt_of_le_of_lt (natDegree_sum_le_of_forall_le (s := Finset.univ)
    (fun i : Fin 20 => C (witnessBaseCoefficient i) * X ^ (i : ℕ)) (n := 19) ?_)
  · decide
  · intro i _
    calc
      (C (witnessBaseCoefficient i) * X ^ (i : ℕ)).natDegree ≤
          (C (witnessBaseCoefficient i)).natDegree + (X ^ (i : ℕ)).natDegree := natDegree_mul_le
      _ ≤ (i : ℕ) := by simp
      _ ≤ 19 := Nat.le_pred_of_lt i.isLt

theorem retainedX_ne_zero : retainedX ≠ 0 := by
  unfold retainedX
  apply AdjoinRoot.mk_eq_zero.not.mpr
  apply not_dvd_of_natDegree_lt retainedXPoly_ne_zero
  rw [p20.natDegree_map, natDegree_p20]
  exact retainedXPoly_natDegree_lt

#print axioms baseFromNat_first_ne_zero
#print axioms retainedX_ne_zero

end CryptoLean.Curve.K163RetainedWitness
