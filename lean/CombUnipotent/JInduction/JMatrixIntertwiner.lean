import CombUnipotent.JInduction.JMatrixFixed
import CombUnipotent.JInduction.JMatrixModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {H U V Z : Type} [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The rectangular sum is the underlying map of an intertwiner. -/
theorem rectangularSum_intertwiner [Fintype H] (S : Representation ℂ H U) (P : Representation ℂ H V)
    (B : U →ₗ[ℂ] V) :
    ∃ F : S.IntertwiningMap P, F.toLinearMap = rectangularSum S P B := by
  refine ⟨Representation.invariantsEquivIntertwiningMap S P
    ⟨rectangularSum S P B, rectangularSum_fixed S P B⟩, ?_⟩
  rfl

end BMSZ.Counting.JInduction
