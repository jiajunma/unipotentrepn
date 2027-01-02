import Mathlib.Logic.Relation
import CombUnipotent.JInduction.JPathMember
import CombUnipotent.JInduction.JRankSelf
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V I : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- Keeping the column line keeps the generated space. -/
theorem rank_column_line [Finite G] (P : Representation ℂ G V) (v : V) (ℓ : V →ₗ[ℂ] ℂ) (hv : v ≠ 0) (hl : ℓ ≠ 0) (c : MonoidAlgebra ℂ G) (hc : ∀ x, P.asAlgebraHom c x = ℓ x • v) (w : V) (hw : w ≠ 0) (hk : ∃ t : ℂ, w = t • v) :
    rankColumn P v = rankColumn P w := by
  apply rank_column_eq_of_mem P v ℓ hv hl c hc w hw
  rcases hk with ⟨t, htw⟩
  rw [htw]
  exact (rankColumn P v).toSubmodule.smul_mem t (rank_column_self P v)

end BMSZ.Counting.JInduction
