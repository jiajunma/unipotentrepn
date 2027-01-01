import CombUnipotent.JInduction.GeneratedModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module Wreath SignedPerm OAI.Saxl
open scoped Classical MonoidAlgebra

variable {H G U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The subtype inclusion is an intertwiner. -/
theorem generated_inclusion_exists (P : Representation ℂ G V) (S : Subrepresentation P) : ∃ i : S.toRepresentation.IntertwiningMap P, ∀ x, i x = x.val := by
  refine ⟨{ toLinearMap := S.toSubmodule.subtype, isIntertwining' := ?_ }, fun x => rfl⟩
  intro g
  apply LinearMap.ext
  intro x
  rfl

end BMSZ.Counting.JInduction
