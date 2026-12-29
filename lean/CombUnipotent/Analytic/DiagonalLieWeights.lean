import CombUnipotent.Analytic.MatrixGeneration
import CombUnipotent.Analytic.MatrixPhases

/-! # Support, eigenvalues and adjacent roots of the standard grading -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
open scoped Matrix.Norms.Operator

theorem matrix_weight_support {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ) (x : Matrix ι ι ℂ)
    (z : ℂ) :
    ⁅Matrix.diagonal d, x⁆ = z • x ↔ ∀ i j, x i j ≠ 0 → d i - d j = z := by
  have hentry (i j : ι) :
      (⁅Matrix.diagonal d, x⁆) i j = (d i - d j) * x i j := by
    change (Matrix.diagonal d * x) i j - (x * Matrix.diagonal d) i j = _
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  constructor
  · intro h i j hij
    have h' : (⁅Matrix.diagonal d, x⁆) i j = (z • x) i j :=
      congrArg (fun m : Matrix ι ι ℂ => m i j) h
    rw [hentry] at h'
    change (d i - d j) * x i j = z * x i j at h'
    exact mul_right_cancel₀ hij h'
  · intro h
    ext i j
    rw [hentry]
    by_cases hij : x i j = 0
    · simp [hij]
    · have hdiff := h i j hij
      change (d i - d j) * x i j = z * x i j
      rw [hdiff]

theorem matrix_opposite_bracket {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) (z : ℂ) :
    ⁅Matrix.single i j z, Matrix.single j i (1 : ℂ)⁆ = Matrix.single i i z - Matrix.single j j z := by
  change Matrix.single i j z * Matrix.single j i (1 : ℂ) -
      Matrix.single j i (1 : ℂ) * Matrix.single i j z = _
  rw [Matrix.single_mul_single_same, Matrix.single_mul_single_same]
  simp

theorem matrix_diagonal_difference_eigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ)
    (i j : ι) :
    (toEnd ℂ (Matrix ι ι ℂ) (Matrix ι ι ℂ) (Matrix.diagonal d)).HasEigenvalue (d i - d j) := by
  have hmem : Matrix.single i j (1 : ℂ) ∈ (toEnd ℂ (Matrix ι ι ℂ) (Matrix ι ι ℂ) (Matrix.diagonal d)).eigenspace (d i - d j) := by
    rw [Module.End.mem_eigenspace_iff]
    exact matrix_single_weight d i j 1
  have hne : Matrix.single i j (1 : ℂ) ≠ 0 := by
    intro h
    have h' := congrArg (fun m : Matrix ι ι ℂ => m i j) h
    rw [Matrix.single_apply_same] at h'
    simp at h'
  show (toEnd ℂ (Matrix ι ι ℂ) (Matrix ι ι ℂ) (Matrix.diagonal d)).eigenspace (d i - d j) ≠ ⊥
  intro hbot
  rw [hbot, Submodule.mem_bot] at hmem
  exact hne hmem

theorem matrix_single_three_weights {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ) {i j : ι}
    (hd : d i - d j = 0 ∨ d i - d j = 2 ∨ d i - d j = -2) (z : ℂ) :
    Matrix.single i j z ∈ threeWeightSpan (Matrix.diagonal d) := by
  apply LieSubalgebra.subset_lieSpan
  change ⁅Matrix.diagonal d, Matrix.single i j z⁆ = 0 ∨
    ⁅Matrix.diagonal d, Matrix.single i j z⁆ = (2 : ℂ) • Matrix.single i j z ∨
    ⁅Matrix.diagonal d, Matrix.single i j z⁆ = (-2 : ℂ) • Matrix.single i j z
  rcases hd with h | h | h
  · left
    rw [matrix_single_weight, h, zero_smul]
  · right
    left
    rw [matrix_single_weight, h]
  · right
    right
    rw [matrix_single_weight, h]

theorem matrix_standard_lower {n : ℕ} {i j : Fin n} (h : i.val = j.val + 1) (z : ℂ) :
    Matrix.single i j z ∈ threeWeightSpan (matrixPrincipal n) := by
  unfold threeWeightSpan
  apply LieSubalgebra.subset_lieSpan
  right
  right
  unfold matrixPrincipal
  rw [matrix_single_weight, matrix_standard_weight]
  have h' : (i.val : ℂ) = (j.val : ℂ) + 1 := by
    exact_mod_cast h
  rw [show (2 : ℂ) * ((j.val : ℂ) - (i.val : ℂ)) = -2 by rw [h']; ring]

theorem matrix_standard_upper {n : ℕ} {i j : Fin n} (h : j.val = i.val + 1) (z : ℂ) :
    Matrix.single i j z ∈ threeWeightSpan (matrixPrincipal n) := by
  apply LieSubalgebra.subset_lieSpan
  refine Or.inr (Or.inl ?_)
  unfold matrixPrincipal
  rw [matrix_single_weight, matrix_standard_weight]
  have hs : (2 : ℂ) * ((j.val : ℂ) - (i.val : ℂ)) = 2 := by
    rw [h]
    push_cast
    ring
  rw [hs]

end BMSZ.Counting.Analytic
