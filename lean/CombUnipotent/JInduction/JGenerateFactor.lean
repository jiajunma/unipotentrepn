import CombUnipotent.JInduction.GeneratedModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module Wreath SignedPerm OAI.Saxl
open scoped Classical MonoidAlgebra

variable {H G U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The lift followed by inclusion is the original map. -/
theorem generated_lift_post
    (φ : H →* G) (A : Representation ℂ H U) (P : Representation ℂ G V)
    (f : A.IntertwiningMap (P.comp φ))
    (a : A.IntertwiningMap ((generated φ A P f).toRepresentation.comp φ))
    (ha : ∀ x, (a x).val = f x)
    (i : (generated φ A P f).toRepresentation.IntertwiningMap P)
    (hi : ∀ x, i x = x.val) :
    post φ A i a = f := by
  apply IntertwiningMap.ext (LinearMap.ext fun x => ?_)
  change i (a x) = f x
  rw [hi, ha]

end BMSZ.Counting.JInduction
