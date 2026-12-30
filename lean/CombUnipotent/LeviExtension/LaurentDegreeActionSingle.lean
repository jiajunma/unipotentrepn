import CombUnipotent.LeviExtension.LaurentDegreeActionAll
import CombUnipotent.LeviExtension.LaurentInverseSingle

/-! # Degree action preserves each Laurent monomial and acts by D on its coefficient -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open LaurentPolynomial

attribute [local instance] coeffModule

variable (P U : Type) [CommRing P] [Algebra ℂ P] [AddCommGroup U] [Module ℂ U]
    [Module P U] [IsScalarTower ℂ P U]

/-- Degree action preserves each Laurent monomial and acts by D on its coefficient. -/
theorem laurent_degree_action_single (D : End ℂ U) (i : ℤ) (x : U) :
    laurentDegreeAction P U D ((T i : punctured P U) ⊗ₜ[coeff P U] x) =
      (T i : punctured P U) ⊗ₜ[coeff P U] (D x) := by
  have h := laurent_degree_action_all (P := P) (U := U) D
    ((T i : punctured P U) ⊗ₜ[coeff P U] x)
  have h' := congrArg (fun y => (laurentCoefficientsComplex P U).symm y) h
  have h'' :
      laurentDegreeAction P U D
          ((T i : punctured P U) ⊗ₜ[coeff P U] x) =
        (laurentCoefficientsComplex P U).symm
          (laurentOperatorMap D
            (laurentCoefficientsComplex P U
              ((T i : punctured P U) ⊗ₜ[coeff P U] x))) := by
    simpa using h'
  rw [laurent_coefficient_single (P := P) (U := U)] at h''
  calc
    laurentDegreeAction P U D
        ((T i : punctured P U) ⊗ₜ[coeff P U] x) =
      (laurentCoefficientsComplex P U).symm
        (laurentOperatorMap D (Finsupp.single i x : ℤ →₀ U)) := h''
    _ = (laurentCoefficientsComplex P U).symm
        (Finsupp.single i (D x) : ℤ →₀ U) := by
      congr 1
      simp [laurentOperatorMap]
    _ = (T i : punctured P U) ⊗ₜ[coeff P U] (D x) :=
      laurent_inverse_single (P := P) (U := U) i (D x)

end BMSZ.Theory.LeviExtension.Effective
