import CryptoLean.Curve.K163EndpointCertificate

/-!
# Concrete K-163 signed Vélu point evaluations

The native degree-45,641 certificate reports the three base-field evaluations
in the signed composition chain.  This file checks the characteristic-two
Hasse-derivative formulas on those exact masks and lifts the checks to the
concrete `K163BaseField`.

This proves the coordinate arithmetic of the reported evaluations.  It does
not prove that the reported elementary inverse sums were produced by all
22,820 kernel abscissae, that the resulting function is an additive
homomorphism, or that either endpoint has an ECDLP advantage.
-/

set_option autoImplicit false

open CryptoLean.Curve.K163BinaryTower
open CryptoLean.Curve.K163RetainedWitness

namespace CryptoLean.Curve.K163VeluEvaluation

abbrev fMul (a b : ℕ) : ℕ := natMulMod 163 201 a b

abbrev fSquare (a : ℕ) : ℕ := natSquareMod 163 201 a

/-- The x-coordinate formula `X = x + A + A²`, with
`A = x * (h'/h)`.  The kernel half-size is 22,820, so its parity term is
zero. -/
def veluXNat (x e1 : ℕ) : ℕ :=
  let a := fMul x e1
  (x ^^^ a) ^^^ fSquare a

/-- The signed y-coordinate formula expressed through
`e_j = h^[j](x) / h(x)` for `j = 1, 2, 3`. -/
def veluYNat (x y e1 e2 e3 : ℕ) : ℕ :=
  let l2 := fSquare e1
  let p3 := (fMul l2 e1 ^^^ fMul e1 e2) ^^^ e3
  let x2 := fSquare x
  let x3 := fMul x2 x
  let a := fMul x e1
  let a2 := fSquare a
  let yCoefficient := (1 ^^^ e1) ^^^ fMul x l2
  let z3Sum := (fMul x e1 ^^^ fMul x2 l2) ^^^ fMul x3 p3
  ((fMul yCoefficient y ^^^ fMul x (a2 ^^^ a)) ^^^ a) ^^^ z3Sum

noncomputable def veluX (x e1 : K163BaseField) : K163BaseField :=
  let a := x * e1
  x + a + a ^ 2

noncomputable def veluY (x y e1 e2 e3 : K163BaseField) : K163BaseField :=
  let l2 := e1 ^ 2
  let p3 := l2 * e1 + e1 * e2 + e3
  let x2 := x ^ 2
  let x3 := x2 * x
  let a := x * e1
  let a2 := a ^ 2
  let yCoefficient := 1 + e1 + x * l2
  let z3Sum := x * e1 + x2 * l2 + x3 * p3
  yCoefficient * y + x * (a2 + a) + a + z3Sum

theorem baseFromNat_veluX (x e1 : ℕ) :
    baseFromNat (veluXNat x e1) = veluX (baseFromNat x) (baseFromNat e1) := by
  simp only [veluXNat, veluX]
  rw [baseFromNat_xor, baseFromNat_xor, baseFromNat_square, baseFromNat_mul]

theorem baseFromNat_one : baseFromNat 1 = 1 := by
  have h : decodeNat 163 1 = true :: List.replicate 162 false := by
    change decodeNat (162 + 1) (Nat.bit true 0) = _
    rw [decodeNat_bit, decodeNat_zero]
  unfold baseFromNat bitsPoly
  rw [h]
  rw [bitsEval, bitsEval_replicate_false]
  simp

theorem baseFromNat_veluY (x y e1 e2 e3 : ℕ) :
    baseFromNat (veluYNat x y e1 e2 e3) =
      veluY (baseFromNat x) (baseFromNat y) (baseFromNat e1)
        (baseFromNat e2) (baseFromNat e3) := by
  simp only [veluYNat, veluY]
  simp only [baseFromNat_xor, baseFromNat_square, baseFromNat_mul, baseFromNat_one]

structure EvaluationMasks where
  inputX : ℕ
  inputY : ℕ
  inverseElementary1 : ℕ
  inverseElementary2 : ℕ
  inverseElementary3 : ℕ
  outputX : ℕ
  outputY : ℕ

def forwardGenerator : EvaluationMasks where
  inputX := 0x02FE13C0537BBC11ACAA07D793DE4E6D5E5C94EEE8
  inputY := 0x0289070FB05D38FF58321F2E800536D538CCDAA3D9
  inverseElementary1 := 0x0D34062A7DD8D5BEAB5CADCE95227285104B0C360
  inverseElementary2 := 0x16974781F35817BF5EE8C34466227B839F8A75BAD
  inverseElementary3 := 0x321FDD4309C4A98142FD46BE1C4934AD74083B881
  outputX := 0x0457FAB51168DB11117DC1614CED7E56C07BA0D957
  outputY := 0x07AF3D03E5A17674B26B18DAF51DBDC3094301257B

def dualForward : EvaluationMasks where
  inputX := 0x0457FAB51168DB11117DC1614CED7E56C07BA0D957
  inputY := 0x07AF3D03E5A17674B26B18DAF51DBDC3094301257B
  inverseElementary1 := 0x0467005B225DB6AC3A9CE98CD4FCCBA8CA90F05B9F
  inverseElementary2 := 0x0347CC9928FAF5401E25292A040FE370E3FECAA0E5
  inverseElementary3 := 0x0706A0DB0EE7107C4A783AC7111A698C81864E723F
  outputX := 0x013A0D3EF5CBA74092C8E4F274F0C0F54E6F10A072
  outputY := 0x05BC28F8756534C0D0ACA11FDF3BCABAA2C178EE59

def forwardDual : EvaluationMasks where
  inputX := 0x013A0D3EF5CBA74092C8E4F274F0C0F54E6F10A072
  inputY := 0x05BC28F8756534C0D0ACA11FDF3BCABAA2C178EE59
  inverseElementary1 := 0x023B997A31D85A3ACF78DD4A0FBBF7C57DDA7A489B
  inverseElementary2 := 0x0779BD9A4E38861337215477C60311705321CF7C80
  inverseElementary3 := 0x028DDFCE25FF546AC8BED5266D5FCD518B9E6F5AEC
  outputX := 0x0107026B067D2A9382A533CC7556CE9B04E88C5FD7
  outputY := 0x0599CE63326213C58FFDF61422F4A28B6C8E10D013

def EvaluationMasks.valid (evaluation : EvaluationMasks) : Prop :=
  veluXNat evaluation.inputX evaluation.inverseElementary1 = evaluation.outputX ∧
    veluYNat evaluation.inputX evaluation.inputY evaluation.inverseElementary1
      evaluation.inverseElementary2 evaluation.inverseElementary3 = evaluation.outputY

def EvaluationMasks.validOverBaseField (evaluation : EvaluationMasks) : Prop :=
  veluX (baseFromNat evaluation.inputX)
      (baseFromNat evaluation.inverseElementary1) =
    baseFromNat evaluation.outputX ∧
  veluY (baseFromNat evaluation.inputX) (baseFromNat evaluation.inputY)
      (baseFromNat evaluation.inverseElementary1)
      (baseFromNat evaluation.inverseElementary2)
      (baseFromNat evaluation.inverseElementary3) =
    baseFromNat evaluation.outputY

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem forwardGenerator_valid : forwardGenerator.valid := by
  constructor <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem dualForward_valid : dualForward.valid := by
  constructor <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem forwardDual_valid : forwardDual.valid := by
  constructor <;> decide +kernel

/-- The output of each reported evaluation is exactly the input of the next
evaluation in the signed forward/dual/forward chain. -/
theorem reported_evaluation_chain_links :
    forwardGenerator.outputX = dualForward.inputX ∧
    forwardGenerator.outputY = dualForward.inputY ∧
    dualForward.outputX = forwardDual.inputX ∧
    dualForward.outputY = forwardDual.inputY := by
  decide +kernel

theorem EvaluationMasks.valid_over_base_field {evaluation : EvaluationMasks}
    (valid : evaluation.valid) : evaluation.validOverBaseField := by
  constructor
  · rw [← baseFromNat_veluX, valid.1]
  · rw [← baseFromNat_veluY, valid.2]

/-- The three exact signed coordinate evaluations in the retained
degree-45,641 composition certificate satisfy the Hasse-derivative point-map
formula in `K163BaseField`. -/
theorem concrete_signed_evaluation_chain :
    forwardGenerator.valid ∧ dualForward.valid ∧ forwardDual.valid ∧
    forwardGenerator.outputX = dualForward.inputX ∧
    forwardGenerator.outputY = dualForward.inputY ∧
    dualForward.outputX = forwardDual.inputX ∧
    dualForward.outputY = forwardDual.inputY :=
  ⟨forwardGenerator_valid, dualForward_valid, forwardDual_valid,
    reported_evaluation_chain_links⟩

theorem forwardGenerator_valid_over_base_field : forwardGenerator.validOverBaseField :=
  EvaluationMasks.valid_over_base_field forwardGenerator_valid

theorem dualForward_valid_over_base_field : dualForward.validOverBaseField :=
  EvaluationMasks.valid_over_base_field dualForward_valid

theorem forwardDual_valid_over_base_field : forwardDual.validOverBaseField :=
  EvaluationMasks.valid_over_base_field forwardDual_valid

#print axioms forwardGenerator_valid
#print axioms dualForward_valid
#print axioms forwardDual_valid
#print axioms reported_evaluation_chain_links
#print axioms concrete_signed_evaluation_chain
#print axioms forwardGenerator_valid_over_base_field
#print axioms dualForward_valid_over_base_field
#print axioms forwardDual_valid_over_base_field

end CryptoLean.Curve.K163VeluEvaluation
