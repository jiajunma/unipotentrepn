import CombUnipotent.JInduction.JCentralOnCopy
import CombUnipotent.JInduction.JRankProject
import CombUnipotent.JInduction.JRankInclusion
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- An equivariant map is scalar on the generating vector. -/
theorem rank_column_generator [Finite G] (P : Representation ℂ G V) (v : V) (ℓ : V →ₗ[ℂ] ℂ) (hv : v ≠ 0) (hl : ℓ ≠ 0) (c : MonoidAlgebra ℂ G) (hc : ∀ x, P.asAlgebraHom c x = ℓ x • v) (L : (rankColumn P v).toRepresentation.IntertwiningMap P) (u : (rankColumn P v).toSubmodule) (hu : u.val = v) : ∃ t : ℂ, L u = t • v := by
  obtain ⟨z, hz⟩ := rank_column_project P v ℓ hv hl c hc
  have hzu : (rankColumn P v).toRepresentation.asAlgebraHom c z = u := by
    apply Subtype.ext
    rw [rank_column_inclusion P (rankColumn P v) c z, hc z.val, hz, one_smul, hu]
  refine ⟨ℓ (L z), ?_⟩
  have hcentral := central_column_intertwiner (rankColumn P v).toRepresentation P L c z
  rw [← hzu]
  exact hcentral.symm.trans (hc (L z))

end BMSZ.Counting.JInduction
