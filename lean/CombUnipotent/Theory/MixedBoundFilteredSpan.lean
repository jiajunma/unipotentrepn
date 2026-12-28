import CombUnipotent.Theory.MixedBoundGrowthSteps
import CombUnipotent.Analysis.IntegralTenNoetherian

/-! # A finite filtration with Lie generators -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis.SectionTen Analysis.SectionTen.Moment Analysis.SectionTen.InductionStep
open Module
open scoped Classical

variable {R : Type} [Ring R] [Algebra ℂ R]

/-- A finite-dimensional generating subspace containing one and
closed under the associative commutator. -/
structure Filtered (R : Type) [Ring R] [Algebra ℂ R] where
  V : Submodule ℂ R
  fg : V.FG
  unit : 1 ≤ V
  commutator : ∀ x ∈ V, ∀ y ∈ V, x*y - y*x ∈ V
  span : Algebra.adjoin ℂ (V : Set R) = ⊤

variable (B : Filtered R)

theorem exhaustive (x : R) : ∃ n : ℕ, x ∈ B.V ^ n := by
  have hx : x ∈ Algebra.adjoin ℂ (B.V : Set R) := by rw [B.span]; trivial
  induction hx using Algebra.adjoin_induction with
  | mem r hr => exact ⟨1,by rw [pow_one]; exact hr⟩
  | algebraMap c => exact ⟨0,by rw [pow_zero]; exact Submodule.mem_one.mpr ⟨c,rfl⟩⟩
  | add r s _ _ h k =>
    obtain ⟨i,hi⟩ := h
    obtain ⟨j,hj⟩ := k
    exact ⟨max i j,Submodule.add_mem _ ((pow_le_pow_right₀ B.unit (le_max_left _ _)) hi)
      ((pow_le_pow_right₀ B.unit (le_max_right _ _)) hj)⟩
  | mul r s _ _ h k =>
    obtain ⟨i,hi⟩ := h
    obtain ⟨j,hj⟩ := k
    exact ⟨i+j,by rw [pow_add]; exact Submodule.mul_mem_mul hi hj⟩

/-- Use the existing graded-module construction with the degree-one
space as the auxiliary space of symbols. -/
theorem coordinates : ∃ p : Coordinate B.V →ₗ[ℂ] B.V, Function.Surjective p := by
  have := Module.Finite.of_fg B.fg
  have he : finrank ℂ B.V ≤ finrank ℂ (Coordinate B.V) := by
    refine le_trans (Nat.le_self_pow (n := 2) (by decide) _) (le_of_eq ?_)
    exact (sq _).trans ((finrank_linearMap ℂ ℂ B.V B.V).symm.trans
      (Subspace.dual_finrank_eq (K := ℂ) (V := B.V →ₗ[ℂ] B.V)).symm)
  obtain ⟨i,hi⟩ := finrank_le_iff_exists_linearMap.mp he
  obtain ⟨p,hp⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  exact ⟨p,fun y ↦ ⟨i y,DFunLike.congr_fun hp y⟩⟩

end BMSZ.Theory.MixedBound
