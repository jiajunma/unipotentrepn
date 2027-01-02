import Mathlib.Logic.Relation
import CombUnipotent.JInduction.JPathEvaluate
import CombUnipotent.JInduction.JRankNormalize
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V I : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- A nonzero middle coefficient is witnessed on a unit row input. -/
theorem rank_sandwich_live (P : Representation ℂ G V) (v : V) (ℓ : V →ₗ[ℂ] ℂ) (hv : v ≠ 0) (c : MonoidAlgebra ℂ G) (hc : ∀ x, P.asAlgebraHom c x = ℓ x • v) (w : V) (m : V →ₗ[ℂ] ℂ) (hm : m ≠ 0) (d : MonoidAlgebra ℂ G) (hd : ∀ x, P.asAlgebraHom d x = m x • w) (h : G) (he : ℓ (P h w) ≠ 0) : P.asAlgebraHom (c * MonoidAlgebra.single h 1 * d) ≠ 0 := by
  obtain ⟨x, hx⟩ := rank_column_normalize m hm
  intro H
  have h0 : P.asAlgebraHom (c * MonoidAlgebra.single h 1 * d) x = 0 := by
    rw [H]
    rfl
  rw [rank_sandwich_eval P v ℓ c hc w m d hd h x, hx, one_mul] at h0
  exact smul_ne_zero he hv h0

end BMSZ.Counting.JInduction
