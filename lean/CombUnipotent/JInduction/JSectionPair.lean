import CombUnipotent.JInduction.JGenerateInclude
import CombUnipotent.JInduction.JGenerateIndex
import CombUnipotent.JInduction.JTensorRetract
import CombUnipotent.JInduction.JSectionCompose

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G H C U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The subgroup inclusion and its retraction on the actual span. -/
theorem generated_split_pair [Finite H] (φ : H →* G) (A : Representation ℂ H U) (P : Representation ℂ G V) (f : A.IntertwiningMap (P.comp φ)) (hf : f ≠ 0) (hA : A.IsIrreducible) : ∃ a : A.IntertwiningMap ((generated φ A P f).toRepresentation.comp φ), ∃ q : Representation.IntertwiningMap ((generated φ A P f).toRepresentation.comp φ) A, (∀ x, (a x).val = f x) ∧ q.toLinearMap.comp a.toLinearMap = LinearMap.id := by
  obtain ⟨i, hi⟩ := generated_inclusion_exists P (generated φ A P f)
  obtain ⟨a, ha⟩ := (generated_post_index φ A P f (generated φ A P f) i hi).mp le_rfl
  obtain ⟨q, hq⟩ := restriction_retraction_exists φ A P f hf hA
  refine ⟨a, q.comp (restrictMap φ i), ?_, retraction_after_post φ A P (generated φ A P f).toRepresentation f i a ha q hq⟩
  intro x
  have hx : i (a x) = f x := congrArg (fun g => g x) ha
  exact (hi (a x)).symm.trans hx

end BMSZ.Counting.JInduction
