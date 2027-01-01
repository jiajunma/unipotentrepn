import CombUnipotent.JInduction.JCentralModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module BMSZ.Counting.Continuation.AV
open scoped Classical MonoidAlgebra

variable {G ι U V Z E X : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup E] [Module ℂ E]
  [AddCommGroup X] [Module ℂ X]

/-- Every algebra element intertwines on the given copy. -/
theorem central_column_intertwiner (S : Representation ℂ G Z) (P : Representation ℂ G V) (i : S.IntertwiningMap P) (r : MonoidAlgebra ℂ G) (z : Z) :
    P.asAlgebraHom r (i z) = i (S.asAlgebraHom r z) := by
  exact ((Representation.IntertwiningMap.equivLinearMapAsModule S P i).map_smul r
    (S.asModuleEquiv.symm z)).symm

end BMSZ.Counting.JInduction
