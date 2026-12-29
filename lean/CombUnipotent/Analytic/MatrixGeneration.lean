import CombUnipotent.Analytic.MatrixGrading

/-! # Brackets of matrix units and Lie subalgebras containing the matrix units -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
open scoped Matrix.Norms.Operator

theorem matrix_single_weight {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℂ) (i j : ι) (z : ℂ) :
    ⁅Matrix.diagonal d, Matrix.single i j z⁆ = (d i - d j) • Matrix.single i j z := by
  change Matrix.diagonal d * Matrix.single i j z - Matrix.single i j z * Matrix.diagonal d =
    (d i - d j) • Matrix.single i j z
  ext r s
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    ring
  · ring

theorem matrix_single_bracket {ι : Type*} [Fintype ι] [DecidableEq ι] {i j k : ι} (hik : i ≠ k)
    (x y : ℂ) :
    ⁅Matrix.single i j x, Matrix.single j k y⁆ = Matrix.single i k (x*y) := by
  change Matrix.single i j x * Matrix.single j k y - Matrix.single j k y * Matrix.single i j x = _
  rw [Matrix.single_mul_single_same]
  simp [Matrix.single_mul_single_of_ne, hik, Ne.symm hik]

theorem matrix_subalgebra_singles {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : LieSubalgebra ℂ (Matrix ι ι ℂ)) (h : ∀ i j, Matrix.single i j (1 : ℂ) ∈ K) :
    K = ⊤ := by
  apply top_unique
  intro M _
  exact Matrix.induction_on' M K.zero_mem
    (fun A B hA hB => K.add_mem hA hB)
    (fun i j x => by
      simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using
        K.smul_mem x (h i j))

theorem matrix_subalgebra_path {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : LieSubalgebra ℂ (Matrix ι ι ℂ)) {i j k : ι} (hik : i ≠ k)
    (hij : Matrix.single i j (1 : ℂ) ∈ K) (hjk : Matrix.single j k (1 : ℂ) ∈ K) :
    Matrix.single i k (1 : ℂ) ∈ K := by
  have h := K.lie_mem hij hjk
  change Matrix.single i j (1 : ℂ) * Matrix.single j k (1 : ℂ) -
    Matrix.single j k (1 : ℂ) * Matrix.single i j (1 : ℂ) ∈ K at h
  simpa [Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne, hik,
    Ne.symm hik] using h

end BMSZ.Counting.Analytic
