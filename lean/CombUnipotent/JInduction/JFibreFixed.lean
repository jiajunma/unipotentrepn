import CombUnipotent.JInduction.JRowRange
import CombUnipotent.JInduction.JCentralOnCopy
import CombUnipotent.JInduction.JCentralAction
import CombUnipotent.JInduction.JQuotModel
import CombUnipotent.JInduction.JCentralModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module BMSZ.Counting.Continuation.AV
open scoped Classical MonoidAlgebra

variable {G ι U V Z A E : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup E] [Module ℂ E]

/-- The central element fixes every vector of the included copy. -/
theorem supported_central_on_copy [Fintype G] [FiniteDimensional ℂ Z]
    (S : Representation ℂ G Z) (P : Representation ℂ G V)
    (i : S.IntertwiningMap P) (hS : S.IsIrreducible) (z : Z) :
    P.asAlgebraHom (centralColumn S) (i z) = i z := by
  simpa [central_column_action S hS] using
    central_column_intertwiner S P i (centralColumn S) z

end BMSZ.Counting.JInduction
