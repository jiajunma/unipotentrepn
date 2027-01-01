import CombUnipotent.JInduction.JGenerateIff
import CombUnipotent.JInduction.JGenerateLinear
import CombUnipotent.JInduction.JGenerateCancel
import CombUnipotent.JInduction.GeneratedModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module Wreath SignedPerm OAI.Saxl
open scoped Classical MonoidAlgebra

variable {H G U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The image of postcomposition detects containment of the generated representation. -/
theorem generated_post_image (φ : H →* G) (A : Representation ℂ H U) (P : Representation ℂ G V) (f : A.IntertwiningMap (P.comp φ)) (B : Representation ℂ G Z) (j : B.IntertwiningMap P) (hj : Function.Injective j) : generated φ A P f ≤ j.range ↔ f ∈ LinearMap.range (post φ A j) := by
  constructor
  · intro hle
    have hmem : ∀ x, f x ∈ j.range := (generated_le_iff φ A P f j.range).mp hle
    obtain ⟨a, ha⟩ := post_linear_section φ A P f B j hj hmem
    refine LinearMap.mem_range.mpr ⟨{ toLinearMap := a, isIntertwining' := post_detects_intertwining φ A P f B j hj a ha }, ?_⟩
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    exact ha x
  · intro hf
    obtain ⟨a', ha'⟩ := LinearMap.mem_range.mp hf
    apply (generated_le_iff φ A P f j.range).mpr
    intro x
    have hx : j (a' x) = f x := congrArg (fun g => g.toLinearMap x) ha'
    exact (IntertwiningMap.mem_range B P j (f x)).mpr ⟨a' x, hx⟩

end BMSZ.Counting.JInduction
