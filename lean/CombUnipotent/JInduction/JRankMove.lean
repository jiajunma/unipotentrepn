import CombUnipotent.JInduction.JRankMem
import CombUnipotent.JInduction.JRankInclusion
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- Every vector of the restricted representation is a translate of the generator. -/
theorem rank_column_move (P : Representation ℂ G V) (v : V) (u : (rankColumn P v).toSubmodule) (hu : u.val = v) (z : (rankColumn P v).toSubmodule) : ∃ a : MonoidAlgebra ℂ G, (rankColumn P v).toRepresentation.asAlgebraHom a u = z := by
  obtain ⟨a, ha⟩ := (rank_column_mem P v z.val).mp z.property
  refine ⟨a, Subtype.ext ?_⟩
  rw [rank_column_inclusion P (rankColumn P v) a u, hu]
  exact ha

end BMSZ.Counting.JInduction
