import CombUnipotent.JInduction.GeneratedModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module Wreath SignedPerm OAI.Saxl
open scoped Classical MonoidAlgebra

variable {H G U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- An intertwiner acting by subtype inclusion is injective. -/
theorem generated_inclusion_injective (P : Representation ℂ G V) (S : Subrepresentation P) (i : S.toRepresentation.IntertwiningMap P) (hi : ∀ x, i x = x.val) : Function.Injective i := by
  intro x y hxy
  exact Subtype.ext ((hi x).symm.trans (hxy.trans (hi y)))

end BMSZ.Counting.JInduction
