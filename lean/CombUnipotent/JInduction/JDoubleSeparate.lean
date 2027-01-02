import CombUnipotent.JInduction.JDoubleTranslate
import CombUnipotent.JInduction.JDoubleChoose
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V I : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- All right translates have zero common kernel in the column. -/
theorem rank_right_separate [Fintype G] (P : Representation ℂ G V) (v : V) (ℓ : V →ₗ[ℂ] ℂ) (hv : v ≠ 0) (hl : ℓ ≠ 0) (c : MonoidAlgebra ℂ G) (hc : ∀ x, P.asAlgebraHom c x = ℓ x • v) (z : (rankColumn P v).toSubmodule) (hz : ∀ h : G, (rankColumn P v).toRepresentation.asAlgebraHom (c * MonoidAlgebra.single h 1) z = 0) : z = 0 := by
  by_contra hz0
  obtain ⟨h, hn⟩ := rank_right_witness P v ℓ hv hl c hc z hz0
  have htr := rank_right_translate P v ℓ c hc h z
  rw [hz h] at htr
  exact (smul_ne_zero hn hv) (by simpa using htr.symm)

end BMSZ.Counting.JInduction
