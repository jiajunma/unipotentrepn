import CombUnipotent.JInduction.JGenerateMem
import CombUnipotent.JInduction.JGenerateLeast
import CombUnipotent.JInduction.GeneratedModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module Wreath SignedPerm OAI.Saxl
open scoped Classical MonoidAlgebra

variable {H G U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Universal property of the generated subrepresentation. -/
theorem generated_le_iff (φ : H →* G) (A : Representation ℂ H U) (P : Representation ℂ G V) (f : A.IntertwiningMap (P.comp φ)) (S : Subrepresentation P) : generated φ A P f ≤ S ↔ ∀ x, f x ∈ S := by
  constructor
  · intro h x
    exact h (generated_mem φ A P f x)
  · intro h
    exact generated_le φ A P f S h

end BMSZ.Counting.JInduction
