import CombUnipotent.JInduction.JCentralLeft
import CombUnipotent.JInduction.JCentralAction
import CombUnipotent.JInduction.JCentralCommute
import CombUnipotent.JInduction.JCentralModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module BMSZ.Counting.Continuation.AV
open scoped Classical MonoidAlgebra

variable {G ι U V Z E X : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup E] [Module ℂ E]
  [AddCommGroup X] [Module ℂ X]

/-- The normalized identity lift is a central idempotent. -/
theorem central_column_idempotent [Fintype G] [FiniteDimensional ℂ Z] (S : Representation ℂ G Z) (hS : S.IsIrreducible)  : centralColumn S * centralColumn S = centralColumn S ∧ ∀ r, centralColumn S * r = r * centralColumn S := by
  constructor
  · rw [central_column_mul, central_column_action S hS]
    rfl
  · intro r
    exact central_column_commute S r

end BMSZ.Counting.JInduction
