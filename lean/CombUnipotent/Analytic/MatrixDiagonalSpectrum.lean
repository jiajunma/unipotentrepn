import CombUnipotent.Analytic.MatrixDiagonalAction
import CombUnipotent.Analytic.DiagonalLieWeights
import CombUnipotent.Analytic.StandardDiagonalPeriods

/-! # Adjoint weights of a diagonal matrix -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
open scoped Matrix.Norms.Operator

theorem matrix_diagonal_even_weights {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ) :
    EvenWeights (Matrix.diagonal d) ↔ ∀ i j, ∃ z : ℤ, d i - d j = 2 * (z : ℂ) := by
  constructor
  · intro h i j
    obtain ⟨z, hz⟩ := h (d i - d j) (matrix_diagonal_difference_eigenvalue d i j)
    exact ⟨z, hz⟩
  · intro h
    rw [even_weight_vectors]
    intro v hv a ha
    have hex : ∃ i j, v i j ≠ 0 := by
      classical
      by_contra hne
      apply hv
      ext i j
      by_contra hij
      apply hne
      refine ⟨i, j, ?_⟩
      simpa using hij
    obtain ⟨i, j, hij⟩ := hex
    have hdiff := (matrix_weight_support d v a).mp ha i j hij
    obtain ⟨z, hz⟩ := h i j
    exact ⟨z, hdiff.symm.trans hz⟩

theorem matrix_weight_space_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ) (z : ℂ)
    (h : ∀ i j, d i - d j ≠ z) :
    (toEnd ℂ (Matrix ι ι ℂ) (Matrix ι ι ℂ) (Matrix.diagonal d)).eigenspace z = ⊥ := by
  apply le_antisymm
  · intro x hx
    rw [Submodule.mem_bot]
    rw [Module.End.mem_eigenspace_iff] at hx
    change ⁅Matrix.diagonal d, x⁆ = z • x at hx
    apply Matrix.ext
    intro i j
    change x i j = 0
    by_contra hne
    exact h i j ((matrix_weight_support d x z).mp hx i j hne)
  · exact bot_le

theorem matrix_standard_distinct {n : ℕ} :
    Function.Injective (standardDiagonal n) := by
  intro i j hh
  unfold standardDiagonal at hh
  apply Fin.ext
  apply Nat.cast_injective (R := ℂ)
  apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
  exact sub_right_inj.mp hh

theorem matrix_standard_integral_step {n : ℕ} (i j : Fin n) :
    ∃ k : ℤ, standardDiagonal n i - standardDiagonal n j = 2 * (k : ℂ) := by
  refine ⟨(j.val : ℤ) - (i.val : ℤ), ?_⟩
  rw [matrix_standard_weight]
  push_cast <;> rfl

end BMSZ.Counting.Analytic
