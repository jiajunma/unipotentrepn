import Mathlib.Logic.Relation
import CombUnipotent.JInduction.JRankEquality
import CombUnipotent.JInduction.JRankLe
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V I : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- Any nonzero element of the selected column generates it. -/
theorem rank_column_eq_of_mem [Finite G] (P : Representation ℂ G V) (v : V) (ℓ : V →ₗ[ℂ] ℂ) (hv : v ≠ 0) (hl : ℓ ≠ 0) (c : MonoidAlgebra ℂ G) (hc : ∀ x, P.asAlgebraHom c x = ℓ x • v) (w : V) (hw : w ≠ 0) (h : w ∈ rankColumn P v) : rankColumn P v = rankColumn P w := by
  exact (rank_column_equality P v ℓ hv hl c hc w hw (rank_column_le P w (rankColumn P v) h)).symm

end BMSZ.Counting.JInduction
