import CombUnipotent.JInduction.JRankSelf
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- The column space has a nonzero vector. -/
theorem rank_column_nonzero (P : Representation ℂ G V) (v : V) (hv : v ≠ 0) :
    ∃ z : (rankColumn P v).toSubmodule, z ≠ 0 := by
  refine ⟨⟨v, rank_column_self P v⟩, ?_⟩
  intro h
  apply hv
  exact congrArg Subtype.val h

end BMSZ.Counting.JInduction
