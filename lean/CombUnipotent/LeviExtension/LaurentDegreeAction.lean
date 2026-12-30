import CombUnipotent.LeviExtension.LaurentCoefficientsComplex
import CombUnipotent.LeviExtension.LaurentOperatorMap

/-! # The complex action obtained by applying an operator in every Laurent degree -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open LaurentPolynomial

attribute [local instance] coeffModule

variable (P U : Type) [CommRing P] [Algebra ℂ P] [AddCommGroup U] [Module ℂ U]
    [Module P U] [IsScalarTower ℂ P U]

/-- The complex action obtained by applying an operator in every Laurent degree. -/
def laurentDegreeAction (D : End ℂ U) : End ℂ (laurentValues P U) :=
  (laurentCoefficientsComplex P U).symm.conj (laurentOperatorMap D)

end BMSZ.Theory.LeviExtension.Effective
