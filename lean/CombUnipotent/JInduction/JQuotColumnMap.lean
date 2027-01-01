import CombUnipotent.JInduction.JQuotColumnAdd
import CombUnipotent.JInduction.JQuotColumnScale
import CombUnipotent.JInduction.JQuotModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G ι U V Z A B : Type} [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup B] [Module ℂ B]

/-- The normalized column is a complex linear map to the group algebra. -/
theorem supported_column_linear [Fintype G] [FiniteDimensional ℂ Z]
    (S : Representation ℂ G Z) (i : Z →ₗ[ℂ] V) (q : V →ₗ[ℂ] U) :
    ∃ l : (U →ₗ[ℂ] Z) →ₗ[ℂ] MonoidAlgebra ℂ G,
      ∀ T, l T = supportedColumn S i q T := by
  refine ⟨{ toFun := supportedColumn S i q, map_add' := ?_, map_smul' := ?_ }, ?_⟩
  · exact supported_column_add S i q
  · intro a T
    exact supported_column_smul S i q T a
  · intro T
    rfl

end BMSZ.Counting.JInduction
