import Mathlib.Logic.Relation
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V I : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- Apply a group element between two rank-one actions. -/
theorem rank_sandwich_eval (P : Representation ℂ G V) (v : V) (ℓ : V →ₗ[ℂ] ℂ) (c : MonoidAlgebra ℂ G) (hc : ∀ x, P.asAlgebraHom c x = ℓ x • v) (w : V) (m : V →ₗ[ℂ] ℂ) (d : MonoidAlgebra ℂ G) (hd : ∀ x, P.asAlgebraHom d x = m x • w) (h : G) (x : V) : P.asAlgebraHom (c * MonoidAlgebra.single h 1 * d) x = (m x * ℓ (P h w)) • v := by
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
    Representation.asAlgebraHom_single_one, hd, hc]
  simp only [map_smul, smul_eq_mul]

end BMSZ.Counting.JInduction
