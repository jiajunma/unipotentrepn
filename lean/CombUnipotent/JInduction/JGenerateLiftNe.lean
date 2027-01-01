import CombUnipotent.JInduction.GeneratedModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module Wreath SignedPerm OAI.Saxl
open scoped Classical MonoidAlgebra

variable {H G U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Any lift of a nonzero input map is nonzero. -/
theorem generated_lift_ne_zero (φ : H →* G) (A : Representation ℂ H U) (P : Representation ℂ G V) (f : A.IntertwiningMap (P.comp φ)) (hf : f ≠ 0) (a : A.IntertwiningMap ((generated φ A P f).toRepresentation.comp φ)) (ha : ∀ x, (a x).val = f x) : a ≠ 0 := by
  intro h
  have hfx : ∀ x, f x = 0 := by
    intro x
    rw [← ha x, h]
    rfl
  apply hf
  exact IntertwiningMap.ext (LinearMap.ext fun x => hfx x)

end BMSZ.Counting.JInduction
