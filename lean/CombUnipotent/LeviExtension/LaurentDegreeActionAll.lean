import CombUnipotent.LeviExtension.LaurentDegreeAction

/-! # Complex coefficients intertwine the two actions -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open LaurentPolynomial

attribute [local instance] coeffModule

variable (P U : Type) [CommRing P] [Algebra ℂ P] [AddCommGroup U] [Module ℂ U]
    [Module P U] [IsScalarTower ℂ P U]

/-- Complex coefficients intertwine the two actions. -/
theorem laurent_degree_action_all (D : End ℂ U) (x : laurentValues P U) :
    laurentCoefficientsComplex P U (laurentDegreeAction P U D x) =
      laurentOperatorMap D (laurentCoefficientsComplex P U x) := by
  simp [laurentDegreeAction, LinearEquiv.conj_apply]

end BMSZ.Theory.LeviExtension.Effective
