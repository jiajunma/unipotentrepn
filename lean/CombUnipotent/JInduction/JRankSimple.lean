import CombUnipotent.JInduction.JGenerateDichotomy
import CombUnipotent.JInduction.JGenerateProject
import CombUnipotent.JInduction.JGenerateOrder
import CombUnipotent.JInduction.JRankNonzero
import CombUnipotent.JInduction.JRankEnd
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- The column is irreducible under the ambient group. -/
theorem rank_column_simple [Finite G] (P : Representation ℂ G V) (v : V) (ℓ : V →ₗ[ℂ] ℂ) (hv : v ≠ 0) (hl : ℓ ≠ 0) (c : MonoidAlgebra ℂ G) (hc : ∀ x, P.asAlgebraHom c x = ℓ x • v) : (rankColumn P v).toRepresentation.IsIrreducible := by
  classical
  have hnt := subrep_nontrivial_order (rankColumn P v).toRepresentation
    (rank_column_nonzero P v hv)
  letI : Nontrivial (Subrepresentation (rankColumn P v).toRepresentation) := hnt
  change IsSimpleOrder (Subrepresentation (rankColumn P v).toRepresentation)
  refine { toNontrivial := hnt, eq_bot_or_eq_top := ?_ }
  intro T
  obtain ⟨L, hL, eL⟩ := subrep_projection_exists (rankColumn P v).toRepresentation T
  obtain ⟨t, ht⟩ := rank_column_end P v ℓ hv hl c hc L
  apply subrep_scalar_projection (rankColumn P v).toRepresentation T t
  · intro x
    rw [← ht x]
    exact hL x
  · intro x hx
    rw [← ht x]
    exact eL x hx

end BMSZ.Counting.JInduction
