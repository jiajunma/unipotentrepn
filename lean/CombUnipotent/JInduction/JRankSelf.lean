import CombUnipotent.JInduction.JRankMem
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- The generating vector lies in its column space. -/
theorem rank_column_self (P : Representation ℂ G V) (v : V) : v ∈ rankColumn P v := by
  apply (rank_column_mem P v v).mpr
  exact ⟨1, by simp⟩

end BMSZ.Counting.JInduction
