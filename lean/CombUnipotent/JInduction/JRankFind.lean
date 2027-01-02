import CombUnipotent.JInduction.JRankMem
import CombUnipotent.JInduction.JRankVanishing
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- A row nonzero on a column space detects a group translate. -/
theorem rank_column_find (P : Representation ℂ G V) (w : V) (ℓ : V →ₗ[ℂ] ℂ) (z : V) (hz : z ∈ rankColumn P w) (he : ℓ z ≠ 0) : ∃ h : G, ℓ (P h w) ≠ 0 := by
  obtain ⟨a, ha⟩ := (rank_column_mem P w z).mp hz
  by_contra h
  push_neg at h
  apply he
  rw [← ha]
  exact rank_column_vanishing P w ℓ h a

end BMSZ.Counting.JInduction
