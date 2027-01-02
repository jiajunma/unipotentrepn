import CombUnipotent.JInduction.JRankSelf
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- Inclusion of the column space is nonzero. -/
theorem rank_column_include_ne (P : Representation ℂ G V) (v : V) (hv : v ≠ 0) (i : (rankColumn P v).toRepresentation.IntertwiningMap P) (hi : ∀ x, i x = x.val) : i ≠ 0 := by
  intro h
  have hx := hi (⟨v, rank_column_self P v⟩ : (rankColumn P v).toSubmodule)
  rw [h] at hx
  exact hv (by simpa using hx.symm)

end BMSZ.Counting.JInduction
