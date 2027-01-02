import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V I : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- The inclusion of the actual column is injective. -/
theorem rank_inclusion_injective (P : Representation ℂ G V) (v : V) (i : (rankColumn P v).toRepresentation.IntertwiningMap P) (hi : ∀ y, i y = y.val) : Function.Injective i := by
  intro x y h
  apply Subtype.ext
  exact (hi x).symm.trans (h.trans (hi y))

end BMSZ.Counting.JInduction
