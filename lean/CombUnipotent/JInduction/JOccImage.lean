import CombUnipotent.JInduction.JRankProject
import CombUnipotent.JInduction.JRankInclusion
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- The coefficient reaches the generator inside its own column. -/
theorem rank_column_hits_generator [Finite G] (P : Representation ℂ G V) (v : V) (ℓ : V →ₗ[ℂ] ℂ) (hv : v ≠ 0) (hl : ℓ ≠ 0) (c : MonoidAlgebra ℂ G) (hc : ∀ x, P.asAlgebraHom c x = ℓ x • v) (u : (rankColumn P v).toSubmodule) (hu : u.val = v) : ∃ z : (rankColumn P v).toSubmodule, (rankColumn P v).toRepresentation.asAlgebraHom c z = u := by
  obtain ⟨z, hz⟩ := rank_column_project P v ℓ hv hl c hc
  refine ⟨z, ?_⟩
  apply Subtype.ext
  rw [rank_column_inclusion P (rankColumn P v) c z, hc z.val, hz, one_smul, hu]

end BMSZ.Counting.JInduction
