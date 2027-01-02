import CombUnipotent.JInduction.JRankInclusion
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- Invariant subspaces are stable under every group algebra operator. -/
theorem rank_column_invariant (P : Representation ℂ G V) (S : Subrepresentation P) (a : MonoidAlgebra ℂ G) (x : V) (hx : x ∈ S) : P.asAlgebraHom a x ∈ S := by
  have h := rank_column_inclusion P S a (⟨x, hx⟩ : S.toSubmodule)
  have hp := (S.toRepresentation.asAlgebraHom a (⟨x, hx⟩ : S.toSubmodule)).property
  rw [h] at hp
  exact hp

end BMSZ.Counting.JInduction
