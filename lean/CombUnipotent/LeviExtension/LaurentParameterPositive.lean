import CombUnipotent.LeviExtension.LaurentCoefficientForward
import CombUnipotent.LeviExtension.LaurentCoefficientsComplex

/-! # The forward parameter action shifts the Laurent coefficient index -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open LaurentPolynomial

attribute [local instance] coeffModule

variable (P U : Type) [CommRing P] [Algebra ℂ P] [AddCommGroup U] [Module ℂ U]
    [Module P U] [IsScalarTower ℂ P U]

/-- The forward parameter action shifts the Laurent coefficient index. -/
theorem laurent_parameter_positive (i : ℤ) (x : U) :
    (T (1 : ℤ) : punctured P U) • (laurentCoefficientsComplex P U).symm (Finsupp.single i x) =
      (laurentCoefficientsComplex P U).symm (Finsupp.single (i + 1) x) := by
  apply (laurentCoefficientsComplex P U).injective
  rw [laurent_coefficient_forward]
  simp only [LinearEquiv.apply_symm_apply]
  simp [laurentShift, Finsupp.mapDomain_single]

end BMSZ.Theory.LeviExtension.Effective
