import CombUnipotent.JInduction.JGenerateMem
import CombUnipotent.JInduction.GeneratedModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module Wreath SignedPerm OAI.Saxl
open scoped Classical MonoidAlgebra

variable {H G U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The generated representation has a nonzero vector. -/
theorem generated_nonzero (φ : H →* G) (A : Representation ℂ H U)
    (P : Representation ℂ G V) (f : A.IntertwiningMap (P.comp φ)) (hf : f ≠ 0) :
    ∃ x : (generated φ A P f).toSubmodule, x ≠ 0 := by
  have hex : ∃ u : U, f u ≠ 0 := by
    by_contra h
    apply hf
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro u
    change f u = 0
    by_contra hu
    exact h ⟨u, hu⟩
  obtain ⟨u, hu⟩ := hex
  refine ⟨⟨f u, generated_mem φ A P f u⟩, ?_⟩
  intro hx
  apply hu
  exact congrArg Subtype.val hx

end BMSZ.Counting.JInduction
