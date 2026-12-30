import CombUnipotent.LeviExtension.LaurentInverseSingle
import CombUnipotent.LeviExtension.LaurentLeftShift

/-! # Coefficients intertwine multiplication by T (-1) with the inverse shift -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open LaurentPolynomial

attribute [local instance] coeffModule

variable (P U : Type) [CommRing P] [Algebra ℂ P] [AddCommGroup U] [Module ℂ U]
    [Module P U] [IsScalarTower ℂ P U]

/-- Coefficients intertwine multiplication by T (-1) with the inverse shift. -/
theorem laurent_coefficient_backward (v : laurentValues P U) :
    laurentCoefficientsComplex P U (((T (-1 : ℤ) : punctured P U)) • v) =
      laurentLeftShift ℂ U (laurentCoefficientsComplex P U v) := by
  have haux :
      ∀ f : ℤ →₀ U,
        laurentCoefficientsComplex P U
            (((T (-1 : ℤ) : punctured P U)) •
              (laurentCoefficientsComplex P U).symm f) =
          laurentLeftShift ℂ U f := by
    intro f
    refine Finsupp.induction_linear f ?_ ?_ ?_
    · simp
    · intro f g hf hg
      simp only [map_add, smul_add, hf, hg]
    · intro i x
      rw [laurent_inverse_single (P := P) (U := U),
        TensorProduct.smul_tmul']
      simp only [smul_eq_mul]
      rw [← LaurentPolynomial.T_add]
      have hi : (-1 : ℤ) + i = i - 1 := by ring
      rw [hi, laurent_coefficient_single (P := P) (U := U)]
      simp [laurentLeftShift, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single]
  simpa using haux (laurentCoefficientsComplex P U v)

end BMSZ.Theory.LeviExtension.Effective
