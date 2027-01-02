import Mathlib.Logic.Relation
import CombUnipotent.JInduction.JPathEvaluate
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V I : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- A zero middle coefficient kills the action of the sandwich. -/
theorem rank_sandwich_vanish (P : Representation ℂ G V) (v : V) (ℓ : V →ₗ[ℂ] ℂ) (c : MonoidAlgebra ℂ G) (hc : ∀ x, P.asAlgebraHom c x = ℓ x • v) (w : V) (m : V →ₗ[ℂ] ℂ) (d : MonoidAlgebra ℂ G) (hd : ∀ x, P.asAlgebraHom d x = m x • w) (h : G) (he : ℓ (P h w) = 0) : P.asAlgebraHom (c * MonoidAlgebra.single h 1 * d) = 0 := by
  apply LinearMap.ext
  intro x
  simp only [rank_sandwich_eval P v ℓ c hc w m d hd h x, he, mul_zero, zero_smul, LinearMap.zero_apply]

end BMSZ.Counting.JInduction
