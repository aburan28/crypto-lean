import CryptoLean.Curve.K163VeluEvaluation
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-!
# K-163 degree-45,641 scalar certificate

This file checks both signed composition results against Mathlib's actual
affine elliptic-curve group laws.  Separate 21-step binary addition chains (15
doublings and six additions each) are replayed with an explicit inverse
witness for every nonzero denominator.

The final theorems bind the `dual_forward` coordinates to `[45641]G` on
sect163k1 and the `forward_dual` coordinates to `[45641]forward(G)` on the
endpoint.  They do not bind the reported Hasse aggregates to all 22,820 kernel
abscissae, prove arbitrary-input additivity, or establish an ECDLP advantage.
-/

set_option autoImplicit false

open CryptoLean.Curve.K163BinaryTower
open CryptoLean.Curve.K163EndpointCertificate
open CryptoLean.Curve.K163RetainedWitness
open CryptoLean.Curve.K163VeluEvaluation
open Polynomial

namespace CryptoLean.Curve.K163ScalarCertificate

noncomputable section

abbrev fMul (a b : ℕ) : ℕ := natMulMod 163 201 a b
abbrev fSquare (a : ℕ) : ℕ := natSquareMod 163 201 a

noncomputable def sourceCurve : WeierstrassCurve K163BaseField where
  a₁ := 1
  a₂ := 1
  a₃ := 0
  a₄ := 0
  a₆ := 1

private theorem base_two_eq_zero : (2 : K163BaseField) = 0 := by
  simpa only [map_ofNat, map_zero] using
    congrArg (AdjoinRoot.mk p163) (CharTwo.two_eq_zero : (2 : F2[X]) = 0)

theorem sourceCurve_delta : sourceCurve.Δ = 1 := by
  simp only [sourceCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  linear_combination -279 * base_two_eq_zero

instance : sourceCurve.IsElliptic :=
  ⟨sourceCurve_delta ▸ isUnit_one⟩

def generatorXNat : ℕ := forwardGenerator.inputX
def generatorYNat : ℕ := forwardGenerator.inputY

noncomputable def generatorX : K163BaseField := baseFromNat generatorXNat
noncomputable def generatorY : K163BaseField := baseFromNat generatorYNat

def generatorLeftNat : ℕ := fSquare generatorYNat ^^^ fMul generatorXNat generatorYNat
def generatorRightNat : ℕ :=
  (fMul (fSquare generatorXNat) generatorXNat ^^^ fSquare generatorXNat) ^^^ 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem generator_mask_equation : generatorLeftNat = generatorRightNat := by
  decide +kernel

theorem baseFromNat_one : baseFromNat 1 = 1 :=
  K163VeluEvaluation.baseFromNat_one

set_option maxRecDepth 100000 in
theorem generator_equation :
    sourceCurve.toAffine.Equation generatorX generatorY := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [sourceCurve, generatorX, generatorY, one_mul, zero_mul, add_zero]
  change baseFromNat generatorYNat ^ 2 +
      baseFromNat generatorXNat * baseFromNat generatorYNat =
    baseFromNat generatorXNat ^ 3 + baseFromNat generatorXNat ^ 2 + 1
  calc
    _ = baseFromNat generatorLeftNat := by
      unfold generatorLeftNat
      rw [baseFromNat_xor, baseFromNat_square, baseFromNat_mul]
    _ = baseFromNat generatorRightNat := by rw [generator_mask_equation]
    _ = _ := by
      unfold generatorRightNat
      rw [baseFromNat_xor, baseFromNat_xor, baseFromNat_mul,
        baseFromNat_square, baseFromNat_one]
      ring

noncomputable def generator : sourceCurve.toAffine.Point :=
  WeierstrassCurve.Affine.Point.mk generator_equation

structure NatPoint where
  x : ℕ
  y : ℕ
deriving DecidableEq

def NatPoint.onSource (point : NatPoint) : Prop :=
  (fSquare point.y ^^^ fMul point.x point.y) =
    ((fMul (fSquare point.x) point.x ^^^ fSquare point.x) ^^^ 1)

instance (point : NatPoint) : Decidable point.onSource := by
  unfold NatPoint.onSource
  infer_instance

set_option maxRecDepth 100000 in
theorem NatPoint.equation_of_onSource {point : NatPoint} (valid : point.onSource) :
    sourceCurve.toAffine.Equation (baseFromNat point.x) (baseFromNat point.y) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [sourceCurve, one_mul, zero_mul, add_zero]
  calc
    _ = baseFromNat (fSquare point.y ^^^ fMul point.x point.y) := by
      rw [baseFromNat_xor, baseFromNat_square, baseFromNat_mul]
    _ = baseFromNat ((fMul (fSquare point.x) point.x ^^^ fSquare point.x) ^^^ 1) := by
      rw [valid]
    _ = _ := by
      rw [baseFromNat_xor, baseFromNat_xor, baseFromNat_mul,
        baseFromNat_square, baseFromNat_one]
      ring

noncomputable def NatPoint.toPoint (point : NatPoint) (valid : point.onSource) :
    sourceCurve.toAffine.Point :=
  WeierstrassCurve.Affine.Point.mk (point.equation_of_onSource valid)

def NatPoint.doubleWithInverse (point : NatPoint) (inverse : ℕ) : NatPoint :=
  let lambda := point.x ^^^ fMul point.y inverse
  let outputX := (fSquare lambda ^^^ lambda) ^^^ 1
  let outputY := fSquare point.x ^^^ fMul (lambda ^^^ 1) outputX
  ⟨outputX, outputY⟩

def NatPoint.addWithInverse (left right : NatPoint) (inverse : ℕ) : NatPoint :=
  let lambda := fMul (left.y ^^^ right.y) inverse
  let outputX := ((((fSquare lambda ^^^ lambda) ^^^ left.x) ^^^ right.x) ^^^ 1)
  let outputY := (fMul lambda (left.x ^^^ outputX) ^^^ outputX) ^^^ left.y
  ⟨outputX, outputY⟩

def generatorNatPoint : NatPoint := ⟨generatorXNat, generatorYNat⟩

inductive ChainOp where
  | double (inverse : ℕ)
  | addGenerator (inverse : ℕ)
deriving DecidableEq

def ChainOp.apply (operation : ChainOp) (point : NatPoint) : NatPoint :=
  match operation with
  | .double inverse => point.doubleWithInverse inverse
  | .addGenerator inverse => point.addWithInverse generatorNatPoint inverse

def ChainOp.inverseValid (operation : ChainOp) (point : NatPoint) : Prop :=
  match operation with
  | .double inverse => fMul point.x inverse = 1
  | .addGenerator inverse => fMul (point.x ^^^ generatorXNat) inverse = 1

instance (operation : ChainOp) (point : NatPoint) : Decidable (operation.inverseValid point) := by
  cases operation <;> unfold ChainOp.inverseValid <;> infer_instance

def chainValidFrom : NatPoint → List ChainOp → Prop
  | point, [] => point.onSource
  | point, operation :: operations =>
      point.onSource ∧ operation.inverseValid point ∧
        chainValidFrom (operation.apply point) operations

instance (point : NatPoint) (operations : List ChainOp) :
    Decidable (chainValidFrom point operations) := by
  induction operations generalizing point with
  | nil =>
      change Decidable point.onSource
      infer_instance
  | cons operation operations ih =>
      change Decidable (point.onSource ∧ operation.inverseValid point ∧
        chainValidFrom (operation.apply point) operations)
      infer_instance

def runChain : NatPoint → List ChainOp → NatPoint
  | point, [] => point
  | point, operation :: operations => runChain (operation.apply point) operations

def chainScalar : ℕ → List ChainOp → ℕ
  | scalar, [] => scalar
  | scalar, .double _ :: operations => chainScalar (2 * scalar) operations
  | scalar, .addGenerator _ :: operations => chainScalar (scalar + 1) operations

/-- Inverse witnesses for the left-to-right binary chain for
`45641 = 0b1011001001001001`. -/
def degree45641Program : List ChainOp := [
  .double 0x63F514F39F4587684F96C8DD6558E69339A1EFED9,
  .double 0x663608448B4E087971A044164281ACC3B3F741FA9,
  .addGenerator 0x7744991B2B2B0914D66BA6FB0A39C46752E20398B,
  .double 0x1FF76ABBCF2FA2680CAAEDFA105498B9944A184DD,
  .addGenerator 0x7182858350A453B592997BA0A532DD43FA77ED057,
  .double 0x0DC5CB2F962127A039F45191A1BD594878D629DC4,
  .double 0x0ACC69979473443EDA9952672AA5FFDA8A4BDC259,
  .double 0x62E853B89CC85B15AFC631D02577933A6C4E85505,
  .addGenerator 0x1C0A4A1DC06E9768F1E3CB88E616DADAB0112007D,
  .double 0x60A0E8C6A36F8F0385102F27A702DD9A4FC50C862,
  .double 0x3D262EBC3E48F9E4207B3BA467D691E70E196AD34,
  .double 0x72B9726AFC004E379D84AF6E6ED06CC2F95597C65,
  .addGenerator 0x569A119E393726D2B1625274ACBD076229403FB37,
  .double 0x0B5D24DB6C873AA884C998D1286A883D29CBFA88B,
  .double 0x7494EAFF9C4042E54F1491AE852D4158927045258,
  .double 0x6A6495C7A42EEAA5CB99BF5AD044BCEA41D891931,
  .addGenerator 0x08F8A863F928BC3C88A9A3C2B12239C680B4D503E,
  .double 0x0274A2708704115817918321151925C6FB5C561D5,
  .double 0x7709EEC3796412BC926CFEFEA914E1252DBE05907,
  .double 0x00A93AC13BA9C22EF758DE23707DD365B9B0F1036,
  .addGenerator 0x7437E6451729B084B7765E9F5858BECBAD6684992]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem degree45641_program_valid :
    chainValidFrom generatorNatPoint degree45641Program := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem degree45641_program_result :
    runChain generatorNatPoint degree45641Program =
      ⟨dualForward.outputX, dualForward.outputY⟩ := by
  decide +kernel

theorem degree45641_program_scalar :
    chainScalar 1 degree45641Program = 45641 := by
  decide +kernel

private theorem base_three_eq_one : (3 : K163BaseField) = 1 := by
  linear_combination base_two_eq_zero

private theorem base_neg_eq_self (a : K163BaseField) : -a = a := by
  rw [neg_eq_iff_add_eq_zero, ← two_mul, base_two_eq_zero, zero_mul]

private theorem base_add_self (a : K163BaseField) : a + a = 0 := by
  rw [← two_mul, base_two_eq_zero, zero_mul]

private theorem inverse_witness_over_base_field {denominator inverse : ℕ}
    (valid : fMul denominator inverse = 1) :
    baseFromNat inverse = (baseFromNat denominator)⁻¹ := by
  have validOverBaseField := congrArg baseFromNat valid
  rw [baseFromNat_mul, baseFromNat_one] at validOverBaseField
  apply eq_inv_of_mul_eq_one_right
  exact validOverBaseField

private theorem denominator_ne_zero {denominator inverse : ℕ}
    (valid : fMul denominator inverse = 1) :
    baseFromNat denominator ≠ 0 := by
  have validOverBaseField := congrArg baseFromNat valid
  rw [baseFromNat_mul, baseFromNat_one] at validOverBaseField
  apply left_ne_zero_of_mul_eq_one
  exact validOverBaseField

local instance : DecidableEq K163BaseField := Classical.decEq _

private theorem not_eq_negY_of_x_ne_zero {x y : K163BaseField} (hx : x ≠ 0) :
    y ≠ sourceCurve.toAffine.negY x y := by
  intro h
  have h' : y = y + x := by
    simpa only [sourceCurve, WeierstrassCurve.Affine.negY, one_mul, zero_mul,
      sub_zero, sub_eq_add_neg, base_neg_eq_self, add_zero] using h
  apply hx
  exact add_left_cancel (h'.symm.trans (add_zero y).symm)

set_option maxRecDepth 100000 in
private theorem double_slope_eq (point : NatPoint) (inverse : ℕ)
    (validInverse : fMul point.x inverse = 1) :
    sourceCurve.toAffine.slope
        (baseFromNat point.x) (baseFromNat point.x)
        (baseFromNat point.y) (baseFromNat point.y) =
      baseFromNat (point.x ^^^ fMul point.y inverse) := by
  have hx : baseFromNat point.x ≠ 0 := denominator_ne_zero validInverse
  have hy : baseFromNat point.y ≠
      sourceCurve.toAffine.negY (baseFromNat point.x) (baseFromNat point.y) :=
    not_eq_negY_of_x_ne_zero hx
  have hnum :
      3 * baseFromNat point.x ^ 2 + 2 * sourceCurve.toAffine.a₂ * baseFromNat point.x +
          sourceCurve.toAffine.a₄ - sourceCurve.toAffine.a₁ * baseFromNat point.y =
        baseFromNat point.x ^ 2 + baseFromNat point.y := by
    simp only [sourceCurve, one_mul, zero_mul, add_zero, base_two_eq_zero,
      base_three_eq_one, sub_eq_add_neg, base_neg_eq_self]
  have hden :
      baseFromNat point.y - sourceCurve.toAffine.negY
          (baseFromNat point.x) (baseFromNat point.y) = baseFromNat point.x := by
    simp only [sourceCurve, WeierstrassCurve.Affine.negY, one_mul,
      sub_eq_add_neg, base_neg_eq_self]
    linear_combination base_two_eq_zero * baseFromNat point.y
  rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy]
  rw [hnum, hden]
  rw [baseFromNat_xor, baseFromNat_mul,
    inverse_witness_over_base_field validInverse]
  rw [div_eq_mul_inv]
  rw [pow_two, add_mul, mul_assoc, mul_inv_cancel₀ hx, mul_one]

set_option maxRecDepth 100000 in
private theorem double_toPoint (point : NatPoint) (inverse : ℕ)
    (validPoint : point.onSource)
    (validInverse : fMul point.x inverse = 1)
    (validOutput : (point.doubleWithInverse inverse).onSource) :
    2 • point.toPoint validPoint =
      (point.doubleWithInverse inverse).toPoint validOutput := by
  let x := baseFromNat point.x
  let y := baseFromNat point.y
  let lambdaNat := point.x ^^^ fMul point.y inverse
  let lambda := baseFromNat lambdaNat
  let output := point.doubleWithInverse inverse
  have hx : x ≠ 0 := denominator_ne_zero validInverse
  have hy : y ≠ sourceCurve.toAffine.negY x y := not_eq_negY_of_x_ne_zero hx
  have hslope : sourceCurve.toAffine.slope x x y y = lambda := by
    exact double_slope_eq point inverse validInverse
  have hInverseProduct : x * baseFromNat inverse = 1 := by
    have validOverBaseField := congrArg baseFromNat validInverse
    simpa only [x, baseFromNat_mul, baseFromNat_one] using validOverBaseField
  have hLambdaX : lambda * x = x ^ 2 + y := by
    simp only [lambda, lambdaNat, x, y]
    rw [baseFromNat_xor, baseFromNat_mul]
    calc
      (baseFromNat point.x + baseFromNat point.y * baseFromNat inverse) *
          baseFromNat point.x =
        baseFromNat point.x ^ 2 +
          baseFromNat point.y * (baseFromNat inverse * baseFromNat point.x) := by ring
      _ = baseFromNat point.x ^ 2 + baseFromNat point.y := by
        rw [mul_comm (baseFromNat inverse), hInverseProduct, mul_one]
  have hX : sourceCurve.toAffine.addX x x lambda = baseFromNat output.x := by
    calc
      sourceCurve.toAffine.addX x x lambda = lambda ^ 2 + lambda + 1 := by
        simp only [sourceCurve, WeierstrassCurve.Affine.addX, one_mul,
          sub_eq_add_neg, base_neg_eq_self]
        linear_combination base_two_eq_zero * x
      _ = baseFromNat ((fSquare lambdaNat ^^^ lambdaNat) ^^^ 1) := by
        rw [baseFromNat_xor, baseFromNat_xor, baseFromNat_square, baseFromNat_one]
      _ = baseFromNat output.x := rfl
  have hY : sourceCurve.toAffine.addY x x y lambda = baseFromNat output.y := by
    calc
      sourceCurve.toAffine.addY x x y lambda =
          x ^ 2 + (lambda + 1) * sourceCurve.toAffine.addX x x lambda := by
        simp only [sourceCurve, WeierstrassCurve.Affine.addY,
          WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY,
          one_mul, sub_eq_add_neg, base_neg_eq_self]
        linear_combination hLambdaX + base_two_eq_zero * y
      _ = x ^ 2 + (lambda + 1) * baseFromNat output.x := by rw [hX]
      _ = baseFromNat output.y := by
        calc
          x ^ 2 + (lambda + 1) * baseFromNat output.x =
              baseFromNat (fSquare point.x) +
                baseFromNat (fMul (lambdaNat ^^^ 1) output.x) := by
            rw [baseFromNat_square, baseFromNat_mul, baseFromNat_xor,
              baseFromNat_one]
          _ = baseFromNat
              (fSquare point.x ^^^ fMul (lambdaNat ^^^ 1) output.x) := by
            rw [baseFromNat_xor]
          _ = baseFromNat output.y := rfl
  rw [two_nsmul]
  unfold NatPoint.toPoint WeierstrassCurve.Affine.Point.mk
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy]
  simp only [hslope, hX, hY, output]

private theorem add_generator_slope_eq (point : NatPoint) (inverse : ℕ)
    (validInverse : fMul (point.x ^^^ generatorXNat) inverse = 1) :
    sourceCurve.toAffine.slope
        (baseFromNat point.x) generatorX (baseFromNat point.y) generatorY =
      baseFromNat (fMul (point.y ^^^ generatorYNat) inverse) := by
  have hdenominator : baseFromNat (point.x ^^^ generatorXNat) ≠ 0 :=
    denominator_ne_zero validInverse
  have hx : baseFromNat point.x ≠ generatorX := by
    intro h
    apply hdenominator
    rw [baseFromNat_xor, h]
    exact base_add_self generatorX
  rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
  rw [baseFromNat_mul, baseFromNat_xor,
    inverse_witness_over_base_field validInverse]
  rw [baseFromNat_xor]
  simp only [generatorX, generatorY, sub_eq_add_neg, base_neg_eq_self,
    div_eq_mul_inv]

set_option maxRecDepth 100000 in
private theorem add_generator_toPoint (point : NatPoint) (inverse : ℕ)
    (validPoint : point.onSource)
    (validInverse : fMul (point.x ^^^ generatorXNat) inverse = 1)
    (validOutput : (point.addWithInverse generatorNatPoint inverse).onSource) :
    point.toPoint validPoint + generator =
      (point.addWithInverse generatorNatPoint inverse).toPoint validOutput := by
  let x := baseFromNat point.x
  let y := baseFromNat point.y
  let lambdaNat := fMul (point.y ^^^ generatorYNat) inverse
  let lambda := baseFromNat lambdaNat
  let output := point.addWithInverse generatorNatPoint inverse
  have hdenominator : baseFromNat (point.x ^^^ generatorXNat) ≠ 0 :=
    denominator_ne_zero validInverse
  have hx : x ≠ generatorX := by
    intro h
    apply hdenominator
    have h' : baseFromNat point.x = generatorX := by simpa only [x] using h
    rw [baseFromNat_xor, h']
    exact base_add_self generatorX
  have hslope : sourceCurve.toAffine.slope x generatorX y generatorY = lambda :=
    add_generator_slope_eq point inverse validInverse
  have hX : sourceCurve.toAffine.addX x generatorX lambda = baseFromNat output.x := by
    calc
      sourceCurve.toAffine.addX x generatorX lambda =
          lambda ^ 2 + lambda + x + generatorX + 1 := by
        simp only [sourceCurve, WeierstrassCurve.Affine.addX, one_mul,
          sub_eq_add_neg, base_neg_eq_self]
        ring
      _ = baseFromNat
          ((((fSquare lambdaNat ^^^ lambdaNat) ^^^ point.x) ^^^ generatorXNat) ^^^ 1) := by
        rw [baseFromNat_xor, baseFromNat_xor, baseFromNat_xor,
          baseFromNat_xor, baseFromNat_square, baseFromNat_one]
        rfl
      _ = baseFromNat output.x := rfl
  have hY : sourceCurve.toAffine.addY x generatorX y lambda = baseFromNat output.y := by
    calc
      sourceCurve.toAffine.addY x generatorX y lambda =
          lambda * (x + sourceCurve.toAffine.addX x generatorX lambda) +
            sourceCurve.toAffine.addX x generatorX lambda + y := by
        simp only [sourceCurve, WeierstrassCurve.Affine.addY,
          WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY,
          one_mul, sub_eq_add_neg, base_neg_eq_self]
        ring
      _ = lambda * (x + baseFromNat output.x) + baseFromNat output.x + y := by rw [hX]
      _ = baseFromNat output.y := by
        calc
          lambda * (x + baseFromNat output.x) + baseFromNat output.x + y =
              baseFromNat (fMul lambdaNat (point.x ^^^ output.x)) +
                baseFromNat output.x + baseFromNat point.y := by
            rw [baseFromNat_mul, baseFromNat_xor]
          _ = baseFromNat
              ((fMul lambdaNat (point.x ^^^ output.x) ^^^ output.x) ^^^ point.y) := by
            rw [baseFromNat_xor, baseFromNat_xor]
          _ = baseFromNat output.y := rfl
  unfold NatPoint.toPoint generator WeierstrassCurve.Affine.Point.mk
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx]
  simp only [hslope, hX, hY, output, x, y]

def chainInitialOnSource {point : NatPoint} {operations : List ChainOp}
    (valid : chainValidFrom point operations) : point.onSource := by
  cases operations with
  | nil => exact valid
  | cons _ _ => exact valid.1

def chainFinalOnSource (point : NatPoint) :
    (operations : List ChainOp) → chainValidFrom point operations →
      (runChain point operations).onSource
  | [], valid => valid
  | operation :: operations, valid =>
      chainFinalOnSource (operation.apply point) operations valid.2.2

def ChainOp.applyGroup (operation : ChainOp) (point : sourceCurve.toAffine.Point) :
    sourceCurve.toAffine.Point :=
  match operation with
  | .double _ => 2 • point
  | .addGenerator _ => point + generator

def runGroup : sourceCurve.toAffine.Point → List ChainOp → sourceCurve.toAffine.Point
  | point, [] => point
  | point, operation :: operations => runGroup (operation.applyGroup point) operations

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem runChain_toPoint_eq_runGroup (point : NatPoint) (operations : List ChainOp)
    (valid : chainValidFrom point operations) :
    (runChain point operations).toPoint (chainFinalOnSource point operations valid) =
      runGroup (point.toPoint (chainInitialOnSource valid)) operations := by
  induction operations generalizing point with
  | nil => rfl
  | cons operation operations ih =>
      rcases valid with ⟨validPoint, validInverse, validTail⟩
      change (runChain (operation.apply point) operations).toPoint
          (chainFinalOnSource (operation.apply point) operations validTail) =
        runGroup (operation.applyGroup (point.toPoint validPoint)) operations
      calc
        _ = runGroup
            ((operation.apply point).toPoint (chainInitialOnSource validTail)) operations :=
          ih (operation.apply point) validTail
        _ = runGroup (operation.applyGroup (point.toPoint validPoint)) operations := by
          apply congrArg (fun result => runGroup result operations)
          cases operation with
          | double inverse =>
              exact (double_toPoint point inverse validPoint validInverse
                (chainInitialOnSource validTail)).symm
          | addGenerator inverse =>
              exact (add_generator_toPoint point inverse validPoint validInverse
                (chainInitialOnSource validTail)).symm

theorem runGroup_eq_nsmul (operations : List ChainOp) (scalar : ℕ) :
    runGroup (scalar • generator) operations =
      chainScalar scalar operations • generator := by
  induction operations generalizing scalar with
  | nil => rfl
  | cons operation operations ih =>
      cases operation with
      | double inverse =>
          change runGroup (2 • (scalar • generator)) operations =
            chainScalar (2 * scalar) operations • generator
          rw [smul_smul]
          exact ih (2 * scalar)
      | addGenerator inverse =>
          change runGroup (scalar • generator + generator) operations =
            chainScalar (scalar + 1) operations • generator
          have hadd : scalar • generator + generator = (scalar + 1) • generator := by
            rw [add_nsmul, one_nsmul]
          rw [hadd]
          exact ih (scalar + 1)

set_option maxRecDepth 100000 in
theorem generatorNatPoint_onSource : generatorNatPoint.onSource := by
  simpa only [generatorNatPoint, NatPoint.onSource, generatorLeftNat,
    generatorRightNat] using generator_mask_equation

theorem generatorNatPoint_toPoint :
    generatorNatPoint.toPoint generatorNatPoint_onSource = generator := by
  rfl

def dualForwardOutputNatPoint : NatPoint :=
  ⟨dualForward.outputX, dualForward.outputY⟩

theorem dualForwardOutputNatPoint_onSource : dualForwardOutputNatPoint.onSource := by
  have h := chainFinalOnSource generatorNatPoint degree45641Program
    degree45641_program_valid
  rw [degree45641_program_result] at h
  simpa only [dualForwardOutputNatPoint] using h

noncomputable def dualForwardOutputPoint : sourceCurve.toAffine.Point :=
  dualForwardOutputNatPoint.toPoint dualForwardOutputNatPoint_onSource

set_option maxRecDepth 100000 in
/-- The exact signed output reported for the source-side forward/dual
composition is multiplication by 45,641 of the SEC 2 sect163k1 generator in
Mathlib's actual elliptic-curve point group. -/
theorem dualForward_output_eq_degree45641 :
    dualForwardOutputPoint = 45641 • generator := by
  have hSemantic := runChain_toPoint_eq_runGroup generatorNatPoint
    degree45641Program degree45641_program_valid
  have hStart : generatorNatPoint.toPoint
      (chainInitialOnSource degree45641_program_valid) = generator := by
    rfl
  calc
    dualForwardOutputPoint =
        (runChain generatorNatPoint degree45641Program).toPoint
          (chainFinalOnSource generatorNatPoint degree45641Program
            degree45641_program_valid) := by
      have h := degree45641_program_result
      cases h
      rfl
    _ = runGroup
        (generatorNatPoint.toPoint (chainInitialOnSource degree45641_program_valid))
        degree45641Program := hSemantic
    _ = runGroup generator degree45641Program := by rw [hStart]
    _ = chainScalar 1 degree45641Program • generator := by
      simpa only [one_nsmul] using runGroup_eq_nsmul degree45641Program 1
    _ = 45641 • generator := by rw [degree45641_program_scalar]

/-! ## Endpoint-side scalar composition -/

noncomputable def endpointCurve : WeierstrassCurve K163BaseField where
  a₁ := 1
  a₂ := 1
  a₃ := 0
  a₄ := 0
  a₆ := endpointA6

def endpointA6InverseNat : ℕ :=
  0x6BFD85F760112C2E9C88185161619CC5733665D8B

set_option maxRecDepth 100000 in
theorem endpointA6_inverse_valid :
    fMul endpointA6Nat endpointA6InverseNat = 1 := by
  decide +kernel

theorem endpointA6_ne_zero : endpointA6 ≠ 0 := by
  exact denominator_ne_zero endpointA6_inverse_valid

theorem endpointCurve_delta : endpointCurve.Δ = endpointA6 := by
  simp only [endpointCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  linear_combination
    (-63 * endpointA6 - 216 * endpointA6 ^ 2) * base_two_eq_zero

instance endpointCurve_isElliptic : endpointCurve.IsElliptic := by
  refine ⟨?_⟩
  rw [endpointCurve_delta, isUnit_iff_ne_zero]
  exact endpointA6_ne_zero

theorem endpointGenerator_equation :
    endpointCurve.toAffine.Equation endpointX endpointY := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simpa only [endpointCurve, one_mul, zero_mul, add_zero] using
    endpoint_coordinates_on_curve

noncomputable def endpointGenerator : endpointCurve.toAffine.Point :=
  WeierstrassCurve.Affine.Point.mk endpointGenerator_equation

def NatPoint.onEndpoint (point : NatPoint) : Prop :=
  (fSquare point.y ^^^ fMul point.x point.y) =
    ((fMul (fSquare point.x) point.x ^^^ fSquare point.x) ^^^ endpointA6Nat)

instance (point : NatPoint) : Decidable point.onEndpoint := by
  unfold NatPoint.onEndpoint
  infer_instance

set_option maxRecDepth 100000 in
theorem NatPoint.endpointEquation_of_onEndpoint {point : NatPoint}
    (valid : point.onEndpoint) :
    endpointCurve.toAffine.Equation (baseFromNat point.x) (baseFromNat point.y) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [endpointCurve, one_mul, zero_mul, add_zero]
  calc
    _ = baseFromNat (fSquare point.y ^^^ fMul point.x point.y) := by
      rw [baseFromNat_xor, baseFromNat_square, baseFromNat_mul]
    _ = baseFromNat
        ((fMul (fSquare point.x) point.x ^^^ fSquare point.x) ^^^ endpointA6Nat) := by
      rw [valid]
    _ = _ := by
      rw [baseFromNat_xor, baseFromNat_xor, baseFromNat_mul,
        baseFromNat_square]
      change _ = baseFromNat point.x ^ 3 + baseFromNat point.x ^ 2 +
        baseFromNat endpointA6Nat
      ring

noncomputable def NatPoint.toEndpointPoint (point : NatPoint) (valid : point.onEndpoint) :
    endpointCurve.toAffine.Point :=
  WeierstrassCurve.Affine.Point.mk (point.endpointEquation_of_onEndpoint valid)

def endpointGeneratorNatPoint : NatPoint := ⟨endpointXNat, endpointYNat⟩

def ChainOp.endpointApply (operation : ChainOp) (point : NatPoint) : NatPoint :=
  match operation with
  | .double inverse => point.doubleWithInverse inverse
  | .addGenerator inverse => point.addWithInverse endpointGeneratorNatPoint inverse

def ChainOp.endpointInverseValid (operation : ChainOp) (point : NatPoint) : Prop :=
  match operation with
  | .double inverse => fMul point.x inverse = 1
  | .addGenerator inverse => fMul (point.x ^^^ endpointXNat) inverse = 1

instance (operation : ChainOp) (point : NatPoint) :
    Decidable (operation.endpointInverseValid point) := by
  cases operation <;> unfold ChainOp.endpointInverseValid <;> infer_instance

def endpointChainValidFrom : NatPoint → List ChainOp → Prop
  | point, [] => point.onEndpoint
  | point, operation :: operations =>
      point.onEndpoint ∧ operation.endpointInverseValid point ∧
        endpointChainValidFrom (operation.endpointApply point) operations

instance (point : NatPoint) (operations : List ChainOp) :
    Decidable (endpointChainValidFrom point operations) := by
  induction operations generalizing point with
  | nil =>
      change Decidable point.onEndpoint
      infer_instance
  | cons operation operations ih =>
      change Decidable (point.onEndpoint ∧ operation.endpointInverseValid point ∧
        endpointChainValidFrom (operation.endpointApply point) operations)
      infer_instance

def runEndpointChain : NatPoint → List ChainOp → NatPoint
  | point, [] => point
  | point, operation :: operations =>
      runEndpointChain (operation.endpointApply point) operations

def endpointDegree45641Program : List ChainOp := [
  .double 0x406BAD23288F147A0645603805566BD19D2EDDBA0,
  .double 0x4493A13186C531C3DB751CF0D66D2A757C4C142E9,
  .addGenerator 0x2EE0556902F45AAF1B5BEE9E87E6611317D940433,
  .double 0x2E2B60ECB2B4E60455C4F438269AF714183FB4D5A,
  .addGenerator 0x7E661E3B96B94D07F153DEDE6BEB178AE59F6290E,
  .double 0x41AFD1A495B8530BC43573188407B0D3949248F38,
  .double 0x5928E68408CDE73AC0F05C41167CB632B65AC374A,
  .double 0x1B098817278B04B96F0CD3D732A8323E633C0AD8E,
  .addGenerator 0x345DCAEB62079030480F68686C481A809F156F61F,
  .double 0x59F5B5229E671801D29EFEB544C2F71BAD49A8DD0,
  .double 0x4B2F1F00B01990FF473F9137934338ED644CDC1EC,
  .double 0x54379786A11E0A427F2A9660CA145EED12F46FD01,
  .addGenerator 0x7480A6A70A622243F235349B8BB2C1F1ABE36C1B1,
  .double 0x0839C20B0CD30BE0A6A81F7C3EF52EDE24583D24B,
  .double 0x3603AE51AB5034ED9CF8351C9594CF3C8AD9D2D95,
  .double 0x7C20A626485E2457555B8AE847F8184E0750CF845,
  .addGenerator 0x09E54255EC1B8240D402CD87CAEE0DF91D1730638,
  .double 0x39FA279F826092CCB8FD3C907650DF5B3017951F9,
  .double 0x0741701FCBEC35A1460191FD99E50F9925CED4F39,
  .double 0x7DB869A07C60D9CED728EFD66880EA8BD5ECEE55D,
  .addGenerator 0x2E1086FB97D897CBFDB30AC940865CB2C57F167AA]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem endpoint_degree45641_program_valid :
    endpointChainValidFrom endpointGeneratorNatPoint endpointDegree45641Program := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem endpoint_degree45641_program_result :
    runEndpointChain endpointGeneratorNatPoint endpointDegree45641Program =
      ⟨forwardDual.outputX, forwardDual.outputY⟩ := by
  decide +kernel

theorem endpoint_degree45641_program_scalar :
    chainScalar 1 endpointDegree45641Program = 45641 := by
  decide +kernel

private theorem endpoint_not_eq_negY_of_x_ne_zero {x y : K163BaseField} (hx : x ≠ 0) :
    y ≠ endpointCurve.toAffine.negY x y := by
  intro h
  have h' : y = y + x := by
    simpa only [endpointCurve, WeierstrassCurve.Affine.negY, one_mul, zero_mul,
      sub_zero, sub_eq_add_neg, base_neg_eq_self, add_zero] using h
  apply hx
  exact add_left_cancel (h'.symm.trans (add_zero y).symm)

set_option maxRecDepth 100000 in
private theorem endpoint_double_slope_eq (point : NatPoint) (inverse : ℕ)
    (validInverse : fMul point.x inverse = 1) :
    endpointCurve.toAffine.slope
        (baseFromNat point.x) (baseFromNat point.x)
        (baseFromNat point.y) (baseFromNat point.y) =
      baseFromNat (point.x ^^^ fMul point.y inverse) := by
  have hx : baseFromNat point.x ≠ 0 := denominator_ne_zero validInverse
  have hy : baseFromNat point.y ≠
      endpointCurve.toAffine.negY (baseFromNat point.x) (baseFromNat point.y) :=
    endpoint_not_eq_negY_of_x_ne_zero hx
  have hnum :
      3 * baseFromNat point.x ^ 2 + 2 * endpointCurve.toAffine.a₂ * baseFromNat point.x +
          endpointCurve.toAffine.a₄ - endpointCurve.toAffine.a₁ * baseFromNat point.y =
        baseFromNat point.x ^ 2 + baseFromNat point.y := by
    simp only [endpointCurve, one_mul, zero_mul, add_zero, base_two_eq_zero,
      base_three_eq_one, sub_eq_add_neg, base_neg_eq_self]
  have hden :
      baseFromNat point.y - endpointCurve.toAffine.negY
          (baseFromNat point.x) (baseFromNat point.y) = baseFromNat point.x := by
    simp only [endpointCurve, WeierstrassCurve.Affine.negY, one_mul,
      sub_eq_add_neg, base_neg_eq_self]
    linear_combination base_two_eq_zero * baseFromNat point.y
  rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy]
  rw [hnum, hden]
  rw [baseFromNat_xor, baseFromNat_mul,
    inverse_witness_over_base_field validInverse]
  rw [div_eq_mul_inv]
  rw [pow_two, add_mul, mul_assoc, mul_inv_cancel₀ hx, mul_one]

set_option maxRecDepth 100000 in
private theorem endpoint_double_toPoint (point : NatPoint) (inverse : ℕ)
    (validPoint : point.onEndpoint)
    (validInverse : fMul point.x inverse = 1)
    (validOutput : (point.doubleWithInverse inverse).onEndpoint) :
    2 • point.toEndpointPoint validPoint =
      (point.doubleWithInverse inverse).toEndpointPoint validOutput := by
  let x := baseFromNat point.x
  let y := baseFromNat point.y
  let lambdaNat := point.x ^^^ fMul point.y inverse
  let lambda := baseFromNat lambdaNat
  let output := point.doubleWithInverse inverse
  have hx : x ≠ 0 := denominator_ne_zero validInverse
  have hy : y ≠ endpointCurve.toAffine.negY x y :=
    endpoint_not_eq_negY_of_x_ne_zero hx
  have hslope : endpointCurve.toAffine.slope x x y y = lambda := by
    exact endpoint_double_slope_eq point inverse validInverse
  have hInverseProduct : x * baseFromNat inverse = 1 := by
    have validOverBaseField := congrArg baseFromNat validInverse
    simpa only [x, baseFromNat_mul, baseFromNat_one] using validOverBaseField
  have hLambdaX : lambda * x = x ^ 2 + y := by
    simp only [lambda, lambdaNat, x, y]
    rw [baseFromNat_xor, baseFromNat_mul]
    calc
      (baseFromNat point.x + baseFromNat point.y * baseFromNat inverse) *
          baseFromNat point.x =
        baseFromNat point.x ^ 2 +
          baseFromNat point.y * (baseFromNat inverse * baseFromNat point.x) := by ring
      _ = baseFromNat point.x ^ 2 + baseFromNat point.y := by
        rw [mul_comm (baseFromNat inverse), hInverseProduct, mul_one]
  have hX : endpointCurve.toAffine.addX x x lambda = baseFromNat output.x := by
    calc
      endpointCurve.toAffine.addX x x lambda = lambda ^ 2 + lambda + 1 := by
        simp only [endpointCurve, WeierstrassCurve.Affine.addX, one_mul,
          sub_eq_add_neg, base_neg_eq_self]
        linear_combination base_two_eq_zero * x
      _ = baseFromNat ((fSquare lambdaNat ^^^ lambdaNat) ^^^ 1) := by
        rw [baseFromNat_xor, baseFromNat_xor, baseFromNat_square, baseFromNat_one]
      _ = baseFromNat output.x := rfl
  have hY : endpointCurve.toAffine.addY x x y lambda = baseFromNat output.y := by
    calc
      endpointCurve.toAffine.addY x x y lambda =
          x ^ 2 + (lambda + 1) * endpointCurve.toAffine.addX x x lambda := by
        simp only [endpointCurve, WeierstrassCurve.Affine.addY,
          WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY,
          one_mul, sub_eq_add_neg, base_neg_eq_self]
        linear_combination hLambdaX + base_two_eq_zero * y
      _ = x ^ 2 + (lambda + 1) * baseFromNat output.x := by rw [hX]
      _ = baseFromNat output.y := by
        calc
          x ^ 2 + (lambda + 1) * baseFromNat output.x =
              baseFromNat (fSquare point.x) +
                baseFromNat (fMul (lambdaNat ^^^ 1) output.x) := by
            rw [baseFromNat_square, baseFromNat_mul, baseFromNat_xor,
              baseFromNat_one]
          _ = baseFromNat
              (fSquare point.x ^^^ fMul (lambdaNat ^^^ 1) output.x) := by
            rw [baseFromNat_xor]
          _ = baseFromNat output.y := rfl
  rw [two_nsmul]
  unfold NatPoint.toEndpointPoint WeierstrassCurve.Affine.Point.mk
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy]
  simp only [hslope, hX, hY, output]

private theorem endpoint_add_generator_slope_eq (point : NatPoint) (inverse : ℕ)
    (validInverse : fMul (point.x ^^^ endpointXNat) inverse = 1) :
    endpointCurve.toAffine.slope
        (baseFromNat point.x) endpointX (baseFromNat point.y) endpointY =
      baseFromNat (fMul (point.y ^^^ endpointYNat) inverse) := by
  have hdenominator : baseFromNat (point.x ^^^ endpointXNat) ≠ 0 :=
    denominator_ne_zero validInverse
  have hx : baseFromNat point.x ≠ endpointX := by
    intro h
    apply hdenominator
    rw [baseFromNat_xor, h]
    exact base_add_self endpointX
  rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
  rw [baseFromNat_mul, baseFromNat_xor,
    inverse_witness_over_base_field validInverse]
  rw [baseFromNat_xor]
  simp only [endpointX, endpointY, sub_eq_add_neg, base_neg_eq_self,
    div_eq_mul_inv]

set_option maxRecDepth 100000 in
private theorem endpoint_add_generator_toPoint (point : NatPoint) (inverse : ℕ)
    (validPoint : point.onEndpoint)
    (validInverse : fMul (point.x ^^^ endpointXNat) inverse = 1)
    (validOutput : (point.addWithInverse endpointGeneratorNatPoint inverse).onEndpoint) :
    point.toEndpointPoint validPoint + endpointGenerator =
      (point.addWithInverse endpointGeneratorNatPoint inverse).toEndpointPoint validOutput := by
  let x := baseFromNat point.x
  let y := baseFromNat point.y
  let lambdaNat := fMul (point.y ^^^ endpointYNat) inverse
  let lambda := baseFromNat lambdaNat
  let output := point.addWithInverse endpointGeneratorNatPoint inverse
  have hdenominator : baseFromNat (point.x ^^^ endpointXNat) ≠ 0 :=
    denominator_ne_zero validInverse
  have hx : x ≠ endpointX := by
    intro h
    apply hdenominator
    have h' : baseFromNat point.x = endpointX := by simpa only [x] using h
    rw [baseFromNat_xor, h']
    exact base_add_self endpointX
  have hslope : endpointCurve.toAffine.slope x endpointX y endpointY = lambda :=
    endpoint_add_generator_slope_eq point inverse validInverse
  have hX : endpointCurve.toAffine.addX x endpointX lambda = baseFromNat output.x := by
    calc
      endpointCurve.toAffine.addX x endpointX lambda =
          lambda ^ 2 + lambda + x + endpointX + 1 := by
        simp only [endpointCurve, WeierstrassCurve.Affine.addX, one_mul,
          sub_eq_add_neg, base_neg_eq_self]
        ring
      _ = baseFromNat
          ((((fSquare lambdaNat ^^^ lambdaNat) ^^^ point.x) ^^^ endpointXNat) ^^^ 1) := by
        rw [baseFromNat_xor, baseFromNat_xor, baseFromNat_xor,
          baseFromNat_xor, baseFromNat_square, baseFromNat_one]
        rfl
      _ = baseFromNat output.x := rfl
  have hY : endpointCurve.toAffine.addY x endpointX y lambda = baseFromNat output.y := by
    calc
      endpointCurve.toAffine.addY x endpointX y lambda =
          lambda * (x + endpointCurve.toAffine.addX x endpointX lambda) +
            endpointCurve.toAffine.addX x endpointX lambda + y := by
        simp only [endpointCurve, WeierstrassCurve.Affine.addY,
          WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY,
          one_mul, sub_eq_add_neg, base_neg_eq_self]
        ring
      _ = lambda * (x + baseFromNat output.x) + baseFromNat output.x + y := by rw [hX]
      _ = baseFromNat output.y := by
        calc
          lambda * (x + baseFromNat output.x) + baseFromNat output.x + y =
              baseFromNat (fMul lambdaNat (point.x ^^^ output.x)) +
                baseFromNat output.x + baseFromNat point.y := by
            rw [baseFromNat_mul, baseFromNat_xor]
          _ = baseFromNat
              ((fMul lambdaNat (point.x ^^^ output.x) ^^^ output.x) ^^^ point.y) := by
            rw [baseFromNat_xor, baseFromNat_xor]
          _ = baseFromNat output.y := rfl
  unfold NatPoint.toEndpointPoint endpointGenerator WeierstrassCurve.Affine.Point.mk
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx]
  simp only [hslope, hX, hY, output, x, y]

def endpointChainInitialOnEndpoint {point : NatPoint} {operations : List ChainOp}
    (valid : endpointChainValidFrom point operations) : point.onEndpoint := by
  cases operations with
  | nil => exact valid
  | cons _ _ => exact valid.1

def endpointChainFinalOnEndpoint (point : NatPoint) :
    (operations : List ChainOp) → endpointChainValidFrom point operations →
      (runEndpointChain point operations).onEndpoint
  | [], valid => valid
  | operation :: operations, valid =>
      endpointChainFinalOnEndpoint (operation.endpointApply point) operations valid.2.2

def ChainOp.endpointApplyGroup (operation : ChainOp)
    (point : endpointCurve.toAffine.Point) : endpointCurve.toAffine.Point :=
  match operation with
  | .double _ => 2 • point
  | .addGenerator _ => point + endpointGenerator

def runEndpointGroup :
    endpointCurve.toAffine.Point → List ChainOp → endpointCurve.toAffine.Point
  | point, [] => point
  | point, operation :: operations =>
      runEndpointGroup (operation.endpointApplyGroup point) operations

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem runEndpointChain_toPoint_eq_runGroup (point : NatPoint)
    (operations : List ChainOp) (valid : endpointChainValidFrom point operations) :
    (runEndpointChain point operations).toEndpointPoint
        (endpointChainFinalOnEndpoint point operations valid) =
      runEndpointGroup
        (point.toEndpointPoint (endpointChainInitialOnEndpoint valid)) operations := by
  induction operations generalizing point with
  | nil => rfl
  | cons operation operations ih =>
      rcases valid with ⟨validPoint, validInverse, validTail⟩
      change (runEndpointChain (operation.endpointApply point) operations).toEndpointPoint
          (endpointChainFinalOnEndpoint (operation.endpointApply point) operations validTail) =
        runEndpointGroup
          (operation.endpointApplyGroup (point.toEndpointPoint validPoint)) operations
      calc
        _ = runEndpointGroup
            ((operation.endpointApply point).toEndpointPoint
              (endpointChainInitialOnEndpoint validTail)) operations :=
          ih (operation.endpointApply point) validTail
        _ = runEndpointGroup
            (operation.endpointApplyGroup (point.toEndpointPoint validPoint)) operations := by
          apply congrArg (fun result => runEndpointGroup result operations)
          cases operation with
          | double inverse =>
              exact (endpoint_double_toPoint point inverse validPoint validInverse
                (endpointChainInitialOnEndpoint validTail)).symm
          | addGenerator inverse =>
              exact (endpoint_add_generator_toPoint point inverse validPoint validInverse
                (endpointChainInitialOnEndpoint validTail)).symm

theorem runEndpointGroup_eq_nsmul (operations : List ChainOp) (scalar : ℕ) :
    runEndpointGroup (scalar • endpointGenerator) operations =
      chainScalar scalar operations • endpointGenerator := by
  induction operations generalizing scalar with
  | nil => rfl
  | cons operation operations ih =>
      cases operation with
      | double inverse =>
          change runEndpointGroup (2 • (scalar • endpointGenerator)) operations =
            chainScalar (2 * scalar) operations • endpointGenerator
          rw [smul_smul]
          exact ih (2 * scalar)
      | addGenerator inverse =>
          change runEndpointGroup
              (scalar • endpointGenerator + endpointGenerator) operations =
            chainScalar (scalar + 1) operations • endpointGenerator
          have hadd : scalar • endpointGenerator + endpointGenerator =
              (scalar + 1) • endpointGenerator := by
            rw [add_nsmul, one_nsmul]
          rw [hadd]
          exact ih (scalar + 1)

theorem endpointGeneratorNatPoint_onEndpoint : endpointGeneratorNatPoint.onEndpoint := by
  exact endpointChainInitialOnEndpoint endpoint_degree45641_program_valid

theorem endpointGeneratorNatPoint_toPoint :
    endpointGeneratorNatPoint.toEndpointPoint endpointGeneratorNatPoint_onEndpoint =
      endpointGenerator := by
  rfl

def forwardDualOutputNatPoint : NatPoint :=
  ⟨forwardDual.outputX, forwardDual.outputY⟩

theorem forwardDualOutputNatPoint_onEndpoint : forwardDualOutputNatPoint.onEndpoint := by
  have h := endpointChainFinalOnEndpoint endpointGeneratorNatPoint
    endpointDegree45641Program endpoint_degree45641_program_valid
  rw [endpoint_degree45641_program_result] at h
  simpa only [forwardDualOutputNatPoint] using h

noncomputable def forwardDualOutputPoint : endpointCurve.toAffine.Point :=
  forwardDualOutputNatPoint.toEndpointPoint forwardDualOutputNatPoint_onEndpoint

set_option maxRecDepth 100000 in
/-- The exact signed output reported for the endpoint-side
forward/dual/forward composition is multiplication by 45,641 of the mapped
sect163k1 generator in Mathlib's endpoint elliptic-curve point group. -/
theorem forwardDual_output_eq_degree45641 :
    forwardDualOutputPoint = 45641 • endpointGenerator := by
  have hSemantic := runEndpointChain_toPoint_eq_runGroup endpointGeneratorNatPoint
    endpointDegree45641Program endpoint_degree45641_program_valid
  have hStart : endpointGeneratorNatPoint.toEndpointPoint
      (endpointChainInitialOnEndpoint endpoint_degree45641_program_valid) =
      endpointGenerator := by
    rfl
  calc
    forwardDualOutputPoint =
        (runEndpointChain endpointGeneratorNatPoint endpointDegree45641Program).toEndpointPoint
          (endpointChainFinalOnEndpoint endpointGeneratorNatPoint
            endpointDegree45641Program endpoint_degree45641_program_valid) := by
      have h := endpoint_degree45641_program_result
      cases h
      rfl
    _ = runEndpointGroup
        (endpointGeneratorNatPoint.toEndpointPoint
          (endpointChainInitialOnEndpoint endpoint_degree45641_program_valid))
        endpointDegree45641Program := hSemantic
    _ = runEndpointGroup endpointGenerator endpointDegree45641Program := by rw [hStart]
    _ = chainScalar 1 endpointDegree45641Program • endpointGenerator := by
      simpa only [one_nsmul] using
        runEndpointGroup_eq_nsmul endpointDegree45641Program 1
    _ = 45641 • endpointGenerator := by rw [endpoint_degree45641_program_scalar]

#print axioms generator_mask_equation
#print axioms generator_equation
#print axioms degree45641_program_valid
#print axioms degree45641_program_result
#print axioms degree45641_program_scalar
#print axioms double_toPoint
#print axioms add_generator_toPoint
#print axioms dualForward_output_eq_degree45641
#print axioms endpointA6_inverse_valid
#print axioms endpointCurve_delta
#print axioms endpoint_degree45641_program_valid
#print axioms endpoint_degree45641_program_result
#print axioms endpoint_degree45641_program_scalar
#print axioms endpoint_double_toPoint
#print axioms endpoint_add_generator_toPoint
#print axioms forwardDual_output_eq_degree45641

end
end CryptoLean.Curve.K163ScalarCertificate
