import CombUnipotent.LeviExtension.LaurentCoefficientIntertwine

/-! # The degree action preserves one and products -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open LaurentPolynomial

attribute [local instance] coeffModule

variable (P U : Type) [CommRing P] [Algebra ℂ P] [AddCommGroup U] [Module ℂ U]
    [Module P U] [IsScalarTower ℂ P U]

/-- The degree action preserves one and products. -/
theorem laurent_degree_representation : laurentDegreeAction P U 1 = 1 ∧ ∀ (D E : End ℂ U), laurentDegreeAction P U (D * E) = laurentDegreeAction P U D * laurentDegreeAction P U E := by
  constructor
  · apply LinearMap.ext
    intro w
    apply (laurentCoefficientsComplex P U).injective
    apply Finsupp.ext
    intro i
    rw [laurent_coefficient_intertwine P U (1 : End ℂ U) w i]
    simp
  · intro D E
    apply LinearMap.ext
    intro w
    rw [Module.End.mul_apply]
    apply (laurentCoefficientsComplex P U).injective
    apply Finsupp.ext
    intro i
    calc
      laurentCoefficientsComplex P U (laurentDegreeAction P U (D * E) w) i =
          (D * E) (laurentCoefficientsComplex P U w i) :=
        laurent_coefficient_intertwine P U (D * E) w i
      _ = D (E (laurentCoefficientsComplex P U w i)) := rfl
      _ = D (laurentCoefficientsComplex P U (laurentDegreeAction P U E w) i) := by
        rw [laurent_coefficient_intertwine P U E w i]
      _ = laurentCoefficientsComplex P U
          (laurentDegreeAction P U D (laurentDegreeAction P U E w)) i := by
        rw [laurent_coefficient_intertwine P U D (laurentDegreeAction P U E w) i]

end BMSZ.Theory.LeviExtension.Effective
