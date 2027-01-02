import CombUnipotent.JInduction.JCentralOnCopy
import CombUnipotent.JInduction.JGenerateProject
import CombUnipotent.JInduction.JRankNormalize
import CombUnipotent.JInduction.JRankSelf
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- The row still takes the value one on the column space. -/
theorem rank_column_project [Finite G] (P : Representation ℂ G V) (v : V) (ℓ : V →ₗ[ℂ] ℂ) (hv : v ≠ 0) (hl : ℓ ≠ 0) (c : MonoidAlgebra ℂ G) (hc : ∀ x, P.asAlgebraHom c x = ℓ x • v) : ∃ z : (rankColumn P v).toSubmodule, ℓ z.val = 1 := by
  obtain ⟨x, hx⟩ := rank_column_normalize ℓ hl
  obtain ⟨R, hR, eR⟩ := subrep_projection_exists P (rankColumn P v)
  refine ⟨⟨R x, hR x⟩, ?_⟩
  have key := central_column_intertwiner P P R c x
  rw [hc (R x), hc x, hx, one_smul, eR v (rank_column_self P v)] at key
  have hzero : (ℓ (R x) - 1) • v = 0 := by
    rw [sub_smul, one_smul, key, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right hv)

end BMSZ.Counting.JInduction
