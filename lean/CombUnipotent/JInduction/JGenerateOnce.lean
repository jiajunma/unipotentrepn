import CombUnipotent.JInduction.JGenerateInclude
import CombUnipotent.JInduction.JGenerateIncludeNe
import CombUnipotent.JInduction.JGenerateMultiple
import CombUnipotent.JInduction.GeneratedModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module Wreath SignedPerm OAI.Saxl
open scoped Classical MonoidAlgebra

variable {H G U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- The generated constituent has ambient multiplicity one. -/
theorem generated_ambient_once [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] (φ : H →* G) (A : Representation ℂ H U) (P : Representation ℂ G V) (f : A.IntertwiningMap (P.comp φ)) (hf : f ≠ 0) (hm : finrank ℂ (A.IntertwiningMap (P.comp φ)) = 1) : finrank ℂ ((generated φ A P f).toRepresentation.IntertwiningMap P) = 1 := by
  obtain ⟨i, hi⟩ := generated_inclusion_exists P (generated φ A P f)
  have hi0 : i ≠ 0 := generated_inclusion_ne_zero φ A P f hf i hi
  apply (finrank_eq_one_iff_of_ne_zero' i hi0).mpr
  intro L
  exact generated_map_scalar φ A P f hf hm i hi L

end BMSZ.Counting.JInduction
