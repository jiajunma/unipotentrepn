import CombUnipotent.JInduction.JPathMember
import CombUnipotent.JInduction.JRankDetect
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V I : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- A nonzero vector in the column is detected by one translate. -/
theorem rank_right_witness [Fintype G] (P : Representation ℂ G V) (v : V) (ℓ : V →ₗ[ℂ] ℂ) (hv : v ≠ 0) (hl : ℓ ≠ 0) (c : MonoidAlgebra ℂ G) (hc : ∀ x, P.asAlgebraHom c x = ℓ x • v) (z : (rankColumn P v).toSubmodule) (hz : z ≠ 0) : ∃ h : G, ℓ (P h z.val) ≠ 0 := by
  have hzv : z.val ≠ 0 := by
    intro h
    apply hz
    apply Subtype.ext
    exact h
  exact rank_column_detect P v ℓ hv hl c hc z.val
    (rank_column_eq_of_mem P v ℓ hv hl c hc z.val hzv z.property)

end BMSZ.Counting.JInduction
