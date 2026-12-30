import CombUnipotent.LeviExtension.LaurentDegreeActionAll

/-! # Coefficient evaluation intertwines the degree action -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open LaurentPolynomial

attribute [local instance] coeffModule

variable (P U : Type) [CommRing P] [Algebra ℂ P] [AddCommGroup U] [Module ℂ U]
    [Module P U] [IsScalarTower ℂ P U]

/-- Coefficient evaluation intertwines the degree action. -/
theorem laurent_coefficient_intertwine (D : End ℂ U) (v : laurentValues P U) (i : ℤ) :
    laurentCoefficientsComplex P U (laurentDegreeAction P U D v) i =
      D (laurentCoefficientsComplex P U v i) := by
  exact congrArg (fun f : ℤ →₀ U => f i) (laurent_degree_action_all P U D v)

end BMSZ.Theory.LeviExtension.Effective
