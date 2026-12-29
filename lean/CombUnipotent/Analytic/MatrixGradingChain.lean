import CombUnipotent.Analytic.MatrixElementaryGeneration
import CombUnipotent.Analytic.MatrixScalarPhases
import CombUnipotent.Analytic.DiagonalLieWeights
import CombUnipotent.Analytic.StandardDiagonalPeriods
import CombUnipotent.Analytic.MatrixDiagonalAction
import CombUnipotent.Analytic.UnitData
import CombUnipotent.Analytic.Transport
import CombUnipotent.Analytic.Ratios

/-! # Generators along the standard grading and its adjacent variants -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
open scoped Matrix.Norms.Operator

theorem matrix_principal_generators {n : ℕ} :
    PrincipalGenerators (matrixPrincipal n) := by
  change threeWeightSpan (matrixPrincipal n) = ⊤
  apply matrix_generate_chain
  · intro i
    exact matrix_single_three_weights (standardDiagonal n) (i := i) (j := i)
      (Or.inl (sub_self _)) 1
  · intro i j h
    exact matrix_standard_upper h 1
  · intro i j h
    exact matrix_standard_lower h 1

theorem matrix_slow_diagonal_generates {n : ℕ} (d : Fin n → ℂ)
    (h : ∀ i j : Fin n, j.val = i.val + 1 → d i - d j = 0 ∨ d i - d j = 2 ∨ d i - d j = -2) :
    PrincipalGenerators (Matrix.diagonal d) := by
  change threeWeightSpan (Matrix.diagonal d) = ⊤
  refine matrix_generate_chain (threeWeightSpan (Matrix.diagonal d)) ?_ ?_ ?_
  · intro i
    exact matrix_single_three_weights d (Or.inl (sub_self (d i))) 1
  · intro i j hij
    exact matrix_single_three_weights d (h i j hij) 1
  · intro i j hij
    rcases h j i hij with h0 | h2 | hm2
    · have e : d i - d j = 0 := by linear_combination -h0
      exact matrix_single_three_weights d (Or.inl e) 1
    · have e : d i - d j = -2 := by linear_combination -h2
      exact matrix_single_three_weights d (Or.inr (Or.inr e)) 1
    · have e : d i - d j = 2 := by linear_combination -hm2
      exact matrix_single_three_weights d (Or.inr (Or.inl e)) 1

theorem matrix_standard_kernel {n : ℕ} (x : Matrix (Fin n) (Fin n) ℂ) :
    x ∈ LinearMap.ker (toEnd ℂ (Matrix (Fin n) (Fin n) ℂ) (Matrix (Fin n) (Fin n) ℂ) (matrixPrincipal n)) ↔ ∃ d : Fin n → ℂ, x = Matrix.diagonal d := by
  rw [LinearMap.mem_ker, ← matrix_standard_centralizer_grade]
  change matrixPrincipal n * x - x * matrixPrincipal n = 0 ↔
    matrixPrincipal n * x = x * matrixPrincipal n
  exact sub_eq_zero

theorem matrix_standard_weight_bound {n : ℕ} {x : Matrix (Fin n) (Fin n) ℂ} (hx : x ≠ 0) {z : ℂ}
    (hw : ⁅matrixPrincipal n, x⁆ = z • x) :
    ∃ k : ℤ, z = 2 * (k : ℂ) ∧ -(n : ℤ) < k ∧ k < n := by
  obtain ⟨i, j, hij⟩ : ∃ i j, x i j ≠ 0 := by
    by_contra h
    push_neg at h
    apply hx
    ext i j
    exact h i j
  have hw' : ⁅Matrix.diagonal (standardDiagonal n), x⁆ = z • x := by
    simpa only [matrixPrincipal] using hw
  have hweight := (matrix_weight_support (standardDiagonal n) x z).mp hw' i j hij
  have hz : z = 2 * ((j.val : ℂ) - i.val) := hweight.symm.trans (matrix_standard_weight i j)
  have hi := i.isLt
  have hj := j.isLt
  refine ⟨(j.val : ℤ) - i.val, ?_, ?_, ?_⟩
  · rw [hz]
    push_cast <;> ring
  · omega
  · omega

end BMSZ.Counting.Analytic
