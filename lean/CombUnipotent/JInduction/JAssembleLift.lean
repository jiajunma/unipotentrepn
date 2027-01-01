import CombUnipotent.JInduction.JAssembleImage
import CombUnipotent.JInduction.JMatrixMultiplicity
import CombUnipotent.JInduction.JAssembleModel
import CombUnipotent.JInduction.JMatrixModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H G C C' U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The action of a pushed subgroup matrix on ambient vectors. -/
theorem coset_subgroup_action [Fintype H] [FiniteDimensional ℂ U] (φ : H →* G) (A : Representation ℂ H U) (P : Representation ℂ G V) (hA : A.IsIrreducible) (f : A.IntertwiningMap (P.comp φ)) (hf : f ≠ 0) (hm : finrank ℂ (A.IntertwiningMap (P.comp φ)) = 1) (q : Representation.IntertwiningMap (P.comp φ) A) (hq : q.toLinearMap.comp f.toLinearMap = LinearMap.id) (L : Module.End ℂ U) (v : V) :
  P.asAlgebraHom (MonoidAlgebra.mapDomainAlgHom ℂ ℂ φ (matrixLift A L)) v = f (L (q v)) := by
  rw [coset_lift_action φ A P L,
    matrix_lift_multiplicity_one A (P.comp φ) hA f hf hm q hq L]
  change f.toLinearMap (L (q.toLinearMap v)) = f.toLinearMap (L (q.toLinearMap v))
  rfl

end BMSZ.Counting.JInduction
