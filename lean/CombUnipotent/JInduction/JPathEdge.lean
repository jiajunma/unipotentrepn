import Mathlib.Logic.Relation
import CombUnipotent.JInduction.JPathColumn
import CombUnipotent.JInduction.JPathRow
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V I : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- Preservation of either line suffices for one step. -/
theorem rank_edge_constant [Finite G] (P : Representation ℂ G V) (v : V) (ℓ : V →ₗ[ℂ] ℂ) (hv : v ≠ 0) (hl : ℓ ≠ 0) (c : MonoidAlgebra ℂ G) (hc : ∀ x, P.asAlgebraHom c x = ℓ x • v) (w : V) (m : V →ₗ[ℂ] ℂ) (hw : w ≠ 0) (hm : m ≠ 0) (d : MonoidAlgebra ℂ G) (hd : ∀ x, P.asAlgebraHom d x = m x • w) (hk : (∃ t : ℂ, w = t • v) ∨ (∃ t : ℂ, m = t • ℓ)) : rankColumn P v = rankColumn P w := by
  rcases hk with hk | hk
  · exact rank_column_line P v ℓ hv hl c hc w hw hk
  · exact rank_row_line P v ℓ hv hl c hc w m hw hm d hd hk

end BMSZ.Counting.JInduction
