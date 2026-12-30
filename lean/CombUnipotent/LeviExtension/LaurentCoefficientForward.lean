import CombUnipotent.LeviExtension.LaurentInverseSingle
import CombUnipotent.LeviExtension.LaurentShift

/-! # Coefficients intertwine multiplication by T 1 with the forward shift -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open LaurentPolynomial

attribute [local instance] coeffModule

variable (P U : Type) [CommRing P] [Algebra ℂ P] [AddCommGroup U] [Module ℂ U]
    [Module P U] [IsScalarTower ℂ P U]

/-- Coefficients intertwine multiplication by T 1 with the forward shift. -/
theorem laurent_coefficient_forward (v : laurentValues P U) :
    laurentCoefficientsComplex P U (((T (1 : ℤ) : punctured P U)) • v) =
      laurentShift ℂ U (laurentCoefficientsComplex P U v) := by
  have haux : ∀ f : ℤ →₀ U,
      laurentCoefficientsComplex P U
          ((T (1 : ℤ) : punctured P U) •
            (laurentCoefficientsComplex P U).symm f) =
        laurentShift ℂ U f := by
    intro f
    induction f using Finsupp.induction_linear with
    | zero =>
        simp
    | add f g hf hg =>
        simp only [map_add, smul_add, hf, hg]
    | single i x =>
        rw [laurent_inverse_single (P := P) (U := U)]
        rw [TensorProduct.smul_tmul']
        simp only [smul_eq_mul]
        rw [← LaurentPolynomial.T_add]
        have hidx : (1 : ℤ) + i = i + 1 := by
          exact add_comm (1 : ℤ) i
        rw [hidx, laurent_coefficient_single]
        simp [laurentShift, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  simpa using haux (laurentCoefficientsComplex P U v)

end BMSZ.Theory.LeviExtension.Effective
