import CombUnipotent.LeviExtension.LaurentInverseSingle
import CombUnipotent.LeviExtension.LaurentOperatorMap

/-! # Extension multiplication becomes coefficientwise action by the original P-action -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open LaurentPolynomial

attribute [local instance] coeffModule

variable (P U : Type) [CommRing P] [Algebra ℂ P] [AddCommGroup U] [Module ℂ U]
    [Module P U] [IsScalarTower ℂ P U]

/-- Extension multiplication becomes coefficientwise action by the original P-action. -/
theorem laurent_coefficient_extension (p : P) (v : laurentValues P U) :
    laurentCoefficientsComplex P U ((extension P U p) • v) =
      laurentOperatorMap (Algebra.lsmul ℂ ℂ U p) (laurentCoefficientsComplex P U v) := by
  have hL (x : U) : (Algebra.lsmul ℂ ℂ U p) x = p • x := by
    simp [Algebra.lsmul]
  have haux : ∀ f : ℤ →₀ U,
      laurentCoefficientsComplex P U
          ((extension P U p) • (laurentCoefficientsComplex P U).symm f) =
        laurentOperatorMap (Algebra.lsmul ℂ ℂ U p) f := by
    intro f
    refine Finsupp.induction_linear f ?_ ?_ ?_
    · simp
    · intro f g hf hg
      simp only [map_add, smul_add, hf, hg]
    · intro i x
      rw [laurent_inverse_single, extension_smul, laurent_coefficient_single]
      simp [laurentOperatorMap, Finsupp.mapRange.linearMap, hL]
      classical
      ext j
      change (Finsupp.single i (p • x)) j = p • (Finsupp.single i x) j
      by_cases h : i = j
      · subst j
        simp only [Finsupp.single_eq_same]
      · simp only [Finsupp.single_eq_of_ne' h, smul_zero]
  simpa using haux (laurentCoefficientsComplex P U v)

end BMSZ.Theory.LeviExtension.Effective
