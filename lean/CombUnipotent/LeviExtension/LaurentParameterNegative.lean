import CombUnipotent.LeviExtension.LaurentCoefficientBackward
import CombUnipotent.LeviExtension.LaurentCoefficientsComplex

/-! # The backward shift acts by decreasing Laurent exponents -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open LaurentPolynomial

attribute [local instance] coeffModule

variable (P U : Type) [CommRing P] [Algebra ℂ P] [AddCommGroup U] [Module ℂ U]
    [Module P U] [IsScalarTower ℂ P U]

/-- The backward shift acts by decreasing Laurent exponents. -/
theorem laurent_parameter_negative (i : ℤ) (x : U) :
    (T (-1 : ℤ) : punctured P U) • (laurentCoefficientsComplex P U).symm (Finsupp.single i x) =
      (laurentCoefficientsComplex P U).symm (Finsupp.single (i - 1) x) := by
  apply (laurentCoefficientsComplex P U).injective
  rw [laurent_coefficient_backward P U]
  simp only [LinearEquiv.apply_symm_apply]
  simp [laurentLeftShift]

end BMSZ.Theory.LeviExtension.Effective
