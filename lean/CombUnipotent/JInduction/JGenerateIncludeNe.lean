import CombUnipotent.JInduction.JGenerateNonzero
import CombUnipotent.JInduction.GeneratedModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module Wreath SignedPerm OAI.Saxl
open scoped Classical MonoidAlgebra

variable {H G U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The generated inclusion is nonzero. -/
theorem generated_inclusion_ne_zero (φ : H →* G) (A : Representation ℂ H U) (P : Representation ℂ G V) (f : A.IntertwiningMap (P.comp φ)) (hf : f ≠ 0) (i : (generated φ A P f).toRepresentation.IntertwiningMap P) (hi : ∀ x, i x = x.val) : i ≠ 0 := by
  intro h
  obtain ⟨x, hx⟩ := generated_nonzero φ A P f hf
  apply hx
  apply Subtype.ext
  change x.val = 0
  have hxv : i x = 0 := by
    rw [h]
    simp
  rw [hi x] at hxv
  exact hxv

end BMSZ.Counting.JInduction
