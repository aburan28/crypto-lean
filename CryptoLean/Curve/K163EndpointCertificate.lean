import CryptoLean.Curve.K163RetainedWitness

/-!
# Concrete K-163 degree-45,641 endpoint point

This file binds the base-field coordinates reconstructed from the retained
forward/dual certificate to the concrete binary endpoint equation.  It proves
only the curve equation.  It does not prove root uniqueness, construct the
isogeny, compare arithmetic costs, or establish a weak-curve result.
-/

set_option autoImplicit false

open Polynomial
open CryptoLean.Curve.K163BinaryTower
open CryptoLean.Curve.K163RetainedWitness

namespace CryptoLean.Curve.K163EndpointCertificate

def endpointXNat : ℕ :=
  0x0457FAB51168DB11117DC1614CED7E56C07BA0D957

def endpointYNat : ℕ :=
  0x07AF3D03E5A17674B26B18DAF51DBDC3094301257B

def endpointA6Nat : ℕ :=
  0x07B575404640CE600978BA371E5885CB908DED72C4

noncomputable def endpointX : K163BaseField :=
  baseFromNat endpointXNat

noncomputable def endpointY : K163BaseField :=
  baseFromNat endpointYNat

noncomputable def endpointA6 : K163BaseField :=
  baseFromNat endpointA6Nat

def endpointXSquareNat : ℕ := natSquareMod 163 201 endpointXNat

def endpointYSquareNat : ℕ := natSquareMod 163 201 endpointYNat

def endpointXYNat : ℕ := natMulMod 163 201 endpointXNat endpointYNat

def endpointXCubeNat : ℕ := natMulMod 163 201 endpointXSquareNat endpointXNat

def endpointLeftNat : ℕ := endpointYSquareNat ^^^ endpointXYNat

def endpointRightNat : ℕ :=
  (endpointXCubeNat ^^^ endpointXSquareNat) ^^^ endpointA6Nat

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem endpoint_mask_equation : endpointLeftNat = endpointRightNat := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The reconstructed point satisfies
`y² + xy = x³ + x² + a6` on the degree-45,641 endpoint. -/
theorem endpoint_coordinates_on_curve :
    endpointY ^ 2 + endpointX * endpointY =
      endpointX ^ 3 + endpointX ^ 2 + endpointA6 := by
  change baseFromNat endpointYNat ^ 2 +
      baseFromNat endpointXNat * baseFromNat endpointYNat =
    baseFromNat endpointXNat ^ 3 + baseFromNat endpointXNat ^ 2 +
      baseFromNat endpointA6Nat
  calc
    _ = baseFromNat endpointYSquareNat + baseFromNat endpointXYNat := by
      unfold endpointYSquareNat endpointXYNat
      rw [baseFromNat_square, baseFromNat_mul]
    _ = baseFromNat endpointLeftNat := by
      exact (baseFromNat_xor endpointYSquareNat endpointXYNat).symm
    _ = baseFromNat endpointRightNat := by rw [endpoint_mask_equation]
    _ = (baseFromNat endpointXCubeNat + baseFromNat endpointXSquareNat) +
        baseFromNat endpointA6Nat := by
      unfold endpointRightNat
      rw [baseFromNat_xor, baseFromNat_xor]
    _ = _ := by
      unfold endpointXCubeNat endpointXSquareNat
      rw [baseFromNat_mul, baseFromNat_square]
      ring

#print axioms endpoint_mask_equation
#print axioms endpoint_coordinates_on_curve

end CryptoLean.Curve.K163EndpointCertificate
