import Mathlib.Logic.Relation
import CombUnipotent.JInduction.JRankScalar
import CombUnipotent.JInduction.JRankModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G V I : Type} [Group G] [AddCommGroup V] [Module ℂ V]

/-- Every equivariant ambient map acts by a scalar on the selected column. -/
theorem rank_restriction_scalar [Finite G] (P : Representation ℂ G V) (v : V) (ℓ : V →ₗ[ℂ] ℂ) (hv : v ≠ 0) (hl : ℓ ≠ 0) (c : MonoidAlgebra ℂ G) (hc : ∀ x, P.asAlgebraHom c x = ℓ x • v) (R : P.IntertwiningMap P) : ∃ t : ℂ, ∀ x ∈ rankColumn P v, R x = t • x := by
  obtain ⟨i, hi⟩ := generated_inclusion_exists P (rankColumn P v)
  obtain ⟨t, ht⟩ := rank_column_scalar P v ℓ hv hl c hc (R.comp i)
  refine ⟨t, fun x hx => ?_⟩
  have h := ht ⟨x, hx⟩
  change R (i ⟨x, hx⟩) = t • x at h
  rw [hi] at h
  exact h

end BMSZ.Counting.JInduction
