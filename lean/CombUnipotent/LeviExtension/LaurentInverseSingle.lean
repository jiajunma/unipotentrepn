import CombUnipotent.LeviExtension.LaurentCoefficientsComplex
import CombUnipotent.LeviExtension.LaurentCoefficientSingle

/-! # A single coefficient is inverse to its basis monomial tensor -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open LaurentPolynomial

attribute [local instance] coeffModule

variable (P U : Type) [CommRing P] [Algebra ℂ P] [AddCommGroup U] [Module ℂ U]
    [Module P U] [IsScalarTower ℂ P U]

/-- A single coefficient is inverse to its basis monomial tensor. -/
theorem laurent_inverse_single (i : ℤ) (x : U) :
    (laurentCoefficientsComplex P U).symm (Finsupp.single i x) =
      (T i : punctured P U) ⊗ₜ[coeff P U] x := by
  apply (laurentCoefficientsComplex P U).injective
  rw [LinearEquiv.apply_symm_apply, laurent_coefficient_single]

end BMSZ.Theory.LeviExtension.Effective
