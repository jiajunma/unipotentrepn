import CombUnipotent.JInduction.JRankMem
import CombUnipotent.JInduction.JRankInvariant
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- The column space is the least invariant subspace containing the generator. -/
theorem rank_column_le (P : Representation ℂ G V) (v : V) (S : Subrepresentation P) (hv : v ∈ S) : rankColumn P v ≤ S := by
  intro x hx
  obtain ⟨a, ha⟩ := (rank_column_mem P v x).mp hx
  rw [← ha]
  exact rank_column_invariant P S a v hv

end BMSZ.Counting.JInduction
