import CombUnipotent.JInduction.JCentralLeft
import CombUnipotent.JInduction.JCentralModel
import CombUnipotent.JInduction.JQuotModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module BMSZ.Counting.Continuation.AV
open scoped Classical MonoidAlgebra

variable {G ι U V Z E X : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup E] [Module ℂ E]
  [AddCommGroup X] [Module ℂ X]

/-- The lifted column is fixed by the central idempotent. -/
theorem supported_central_fixed [Fintype G] [FiniteDimensional ℂ Z] (S : Representation ℂ G Z) (hS : S.IsIrreducible) (i : Z →ₗ[ℂ] V) (q : V →ₗ[ℂ] U) (T : U →ₗ[ℂ] Z) : centralColumn S * supportedColumn S i q T = supportedColumn S i q T := by
  rw [central_column_mul]
  unfold supportedColumn
  rw [matrix_lift_action S hS]

end BMSZ.Counting.JInduction
