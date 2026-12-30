import CombUnipotent.LeviExtension.EffectiveLaurentAction
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Algebra.MonoidAlgebra.Module

/-! # Laurent coefficients over the effective ring of the given module -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open LaurentPolynomial

attribute [local instance] coeffModule

variable (P U : Type) [CommRing P] [Algebra ℂ P] [AddCommGroup U] [Module ℂ U]
    [Module P U] [IsScalarTower ℂ P U]

/-- Laurent coefficients over the effective ring of the given module. -/
def laurentCoefficients :
    laurentValues P U ≃ₗ[coeff P U] (ℤ →₀ U) :=
  TensorProduct.equivFinsuppOfBasisLeft (AddMonoidAlgebra.basis ℤ (coeff P U))

end BMSZ.Theory.LeviExtension.Effective
