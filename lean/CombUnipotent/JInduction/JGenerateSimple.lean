import CombUnipotent.JInduction.JGenerateOrder
import CombUnipotent.JInduction.JGenerateNonzero
import CombUnipotent.JInduction.JGenerateProject
import CombUnipotent.JInduction.JGenerateEnd
import CombUnipotent.JInduction.JGenerateDichotomy
import CombUnipotent.JInduction.GeneratedModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module Wreath SignedPerm OAI.Saxl
open scoped Classical MonoidAlgebra

variable {H G U V Z : Type} [Group H] [Group G]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Over a finite ambient group the generated representation is irreducible. -/
theorem generated_irreducible [Finite G] [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] (φ : H →* G) (A : Representation ℂ H U) (P : Representation ℂ G V) (f : A.IntertwiningMap (P.comp φ)) (hf : f ≠ 0) (hm : finrank ℂ (A.IntertwiningMap (P.comp φ)) = 1) : (generated φ A P f).toRepresentation.IsIrreducible := by
  have hnt : Nontrivial (Subrepresentation (generated φ A P f).toRepresentation) :=
    subrep_nontrivial_order (generated φ A P f).toRepresentation
      (generated_nonzero φ A P f hf)
  letI : Nontrivial (Subrepresentation (generated φ A P f).toRepresentation) := hnt
  change IsSimpleOrder (Subrepresentation (generated φ A P f).toRepresentation)
  have hmain : ∀ T : Subrepresentation (generated φ A P f).toRepresentation,
      T = ⊥ ∨ T = ⊤ := by
    intro T
    obtain ⟨L, hLmem, hLid⟩ :=
      subrep_projection_exists (generated φ A P f).toRepresentation T
    obtain ⟨c, hc⟩ := generated_end_scalar φ A P f hf hm L
    refine subrep_scalar_projection (generated φ A P f).toRepresentation T c ?_ ?_
    · intro x
      rw [← hc x]
      exact hLmem x
    · intro x hx
      rw [← hc x]
      exact hLid x hx
  first
    | exact ⟨hnt, hmain⟩
    | exact ⟨hmain⟩

end BMSZ.Counting.JInduction
