import CombUnipotent.JInduction.JGenerateProject
import CombUnipotent.JInduction.JRankFix
import CombUnipotent.JInduction.JRankSelf
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- A nonzero column contained in the selected constituent generates that constituent. -/
theorem rank_column_equality [Finite G] (P : Representation ℂ G V) (v : V) (ℓ : V →ₗ[ℂ] ℂ) (hv : v ≠ 0) (hl : ℓ ≠ 0) (c : MonoidAlgebra ℂ G) (hc : ∀ x, P.asAlgebraHom c x = ℓ x • v) (w : V) (hw : w ≠ 0) (h : rankColumn P w ≤ rankColumn P v) : rankColumn P w = rankColumn P v := by
  apply le_antisymm h
  obtain ⟨R, hR, eR⟩ := subrep_projection_exists P (rankColumn P w)
  have hfix : ∀ y ∈ rankColumn P v, R y = y :=
    rank_column_fix P v ℓ hv hl c hc R w
      (h (rank_column_self P w)) hw
      (eR w (rank_column_self P w))
  intro y hy
  rw [← hfix y hy]
  exact hR y

end BMSZ.Counting.JInduction
