import CombUnipotent.Analytic.DeterminantTangent
import CombUnipotent.Analytic.MatrixGrading

/-! # Differentiating determinant curves at the identity -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap LieModule Filter Topology
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing

theorem det_path_off_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ℂ → Matrix ι ι ℂ} {X :
    Matrix ι ι ℂ} {z : ℂ} (hd : HasDerivAt A X z) (ha : A z = 1) {σ : Equiv.Perm ι} (hs : σ ≠ 1) :
    HasDerivAt (fun w ↦ ∏ i, A w (σ i) i) 0 z := by
  have h := det_path_perm_deriv A X z σ (matrix_path_entry_deriv hd)
  rw [ha] at h
  have hsum :
      (∑ i, (∏ j ∈ Finset.univ.erase i, (1 : Matrix ι ι ℂ) (σ j) j) • X (σ i) i) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    obtain ⟨j, hj, hm⟩ := det_permutation_moved_except hs i
    rw [det_permutation_cofactor_zero hj hm, zero_smul]
  rw [hsum] at h
  exact h

theorem det_path_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ℂ → Matrix ι ι ℂ} {X :
    Matrix ι ι ℂ} {z : ℂ} (hd : HasDerivAt A X z) (ha : A z = 1) :
    HasDerivAt (fun w ↦ ∏ i, A w i i) X.trace z := by
  simpa [ha, Equiv.Perm.one_apply, Matrix.trace, Matrix.diag_apply] using!
    (det_path_perm_deriv A X z (1 : Equiv.Perm ι) (matrix_path_entry_deriv hd))

theorem matrix_exp_entries_at_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) (i j
    : ι) :
    HasDerivAt (fun w : ℂ ↦ NormedSpace.exp (w • X) i j) (X i j) 0 := by
  exact matrix_path_entry_deriv (matrix_exp_line_deriv_zero X) i j

theorem det_affine_path_entry {ι : Type*} [Fintype ι] [DecidableEq ι] (X Y : Matrix ι ι ℂ) (i j :
    ι) (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ (Y + w • X) i j) (X i j) z := by
  change HasDerivAt (fun w : ℂ ↦ Y i j + w * X i j) (X i j) z
  simpa only [one_mul] using! ((hasDerivAt_id' z).mul_const (X i j)).const_add (Y i j)

end BMSZ.Counting.Analytic
