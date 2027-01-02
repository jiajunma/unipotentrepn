import CombUnipotent.JInduction.JRankProject
import CombUnipotent.JInduction.JRankFind
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- Equal column spaces give a nonzero matrix coefficient. -/
theorem rank_column_detect [Finite G] (P : Representation ℂ G V) (v : V) (ℓ : V →ₗ[ℂ] ℂ) (hv : v ≠ 0) (hl : ℓ ≠ 0) (c : MonoidAlgebra ℂ G) (hc : ∀ x, P.asAlgebraHom c x = ℓ x • v) (w : V) (e : rankColumn P v = rankColumn P w) : ∃ h : G, ℓ (P h w) ≠ 0 := by
  obtain ⟨z, hz⟩ := rank_column_project P v ℓ hv hl c hc
  apply rank_column_find P w ℓ z.val
  · rw [← e]
    exact z.property
  · rw [hz]
    exact one_ne_zero

end BMSZ.Counting.JInduction
