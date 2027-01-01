import CombUnipotent.JInduction.JGenerateInclude
import CombUnipotent.JInduction.JGenerateInjective
import CombUnipotent.JInduction.JGenerateMultiple
import CombUnipotent.JInduction.GeneratedModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module Wreath SignedPerm OAI.Saxl
open scoped Classical MonoidAlgebra

variable {H G U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Every equivariant endomorphism of the generated space acts by a scalar. -/
theorem generated_end_scalar [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] (φ : H →* G) (A : Representation ℂ H U) (P : Representation ℂ G V) (f : A.IntertwiningMap (P.comp φ)) (hf : f ≠ 0) (hm : finrank ℂ (A.IntertwiningMap (P.comp φ)) = 1) (L : (generated φ A P f).toRepresentation.IntertwiningMap (generated φ A P f).toRepresentation) : ∃ c : ℂ, ∀ x, L x = c • x := by
  obtain ⟨i, hi⟩ := generated_inclusion_exists P (generated φ A P f)
  obtain ⟨c, hc⟩ := generated_map_scalar φ A P f hf hm i hi (i.comp L)
  refine ⟨c, fun x => ?_⟩
  apply generated_inclusion_injective P (generated φ A P f) i hi
  have hx := congrArg (fun g => g x) hc
  simpa using hx.symm

end BMSZ.Counting.JInduction
