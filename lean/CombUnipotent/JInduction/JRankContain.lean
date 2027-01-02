import CombUnipotent.JInduction.JRankLe
import CombUnipotent.JInduction.JRankRecover
import CombUnipotent.JInduction.JRankSelf
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- Detection implies inclusion of the corresponding actual subspaces. -/
theorem rank_column_contain (P : Representation ℂ G V) (v : V) (ℓ : V →ₗ[ℂ] ℂ) (c : MonoidAlgebra ℂ G) (hc : ∀ x, P.asAlgebraHom c x = ℓ x • v) (w : V) (ht : ∃ h : G, ℓ (P h w) ≠ 0) : rankColumn P v ≤ rankColumn P w := by
  obtain ⟨h, hh⟩ := ht
  apply rank_column_le P v (rankColumn P w)
  exact rank_column_recover P v ℓ c hc (rankColumn P w) (P h w)
    ((rankColumn P w).apply_mem_toSubmodule h (rank_column_self P w)) hh

end BMSZ.Counting.JInduction
