import CombUnipotent.JInduction.JAssembleSingle
import CombUnipotent.JInduction.JAssembleModel
import CombUnipotent.JInduction.JMatrixModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H G C C' U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The subgroup algebra map gives the restricted action on a lifted matrix. -/
theorem coset_lift_action [Fintype H] [FiniteDimensional ℂ U] (φ : H →* G)
    (A : Representation ℂ H U) (P : Representation ℂ G V) (L : Module.End ℂ U) :
    P.asAlgebraHom (MonoidAlgebra.mapDomainAlgHom ℂ ℂ φ (matrixLift A L)) =
      Representation.asAlgebraHom (P.comp φ) (matrixLift A L) := by
  simp only [matrixLift, map_sum, map_smul, coset_push_single,
    Representation.asAlgebraHom_single_one]
  rfl

end BMSZ.Counting.JInduction
