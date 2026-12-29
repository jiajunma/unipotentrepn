import CombUnipotent.Theory.JAMSColumns

/-! # Real linearity and the two quaternionic complex coordinates -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis
open scoped ComplexConjugate Matrix.Norms.Operator

theorem real_columns_add {n : ℕ} (x y : Matrix (Fin n) (Fin n) ℝ) :
    realColumns (x+y) = realColumns x + realColumns y := by
  ext i j
  simp [realColumns]

theorem real_columns_smul {n : ℕ} (t : ℝ) (x : Matrix (Fin n) (Fin n) ℝ) :
    realColumns (t • x) = t • realColumns x := by
  ext i j
  simp [realColumns, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.real_smul]

theorem real_columns_decompose {n : ℕ} (A : Mat n) :
    ∃ x y : Matrix (Fin n) (Fin n) ℝ, realColumns x + Complex.I • realColumns y = A := by
  refine ⟨Matrix.of fun i j ↦ (A i j).re, Matrix.of fun i j ↦ (A i j).im, ?_⟩
  ext i j
  apply Complex.ext <;> simp [realColumns, smul_eq_mul]

theorem quaternion_columns_onto_blocks {n : ℕ} (a b : Mat n) :
    ∃ x : Matrix (Fin n) (Fin n) (Quaternion ℝ), quaternionColumns x = quaternionBlocks a b := by
  refine ⟨Matrix.of fun i j ↦ ⟨(a i j).re, (a i j).im, (b i j).re, (b i j).im⟩, ?_⟩
  rfl

theorem quaternion_columns_smul {n : ℕ} (t : ℝ) (x : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    quaternionColumns (t • x) = t • quaternionColumns x := by
  apply Matrix.ext
  intro i j
  simp only [quaternionColumns, quaternionBlocks, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.smul_apply]
  cases hi : finSumFinEquiv.symm i <;>
    cases hj : finSumFinEquiv.symm j <;>
    apply Complex.ext <;>
    simp [Matrix.smul_apply, Complex.smul_re, Complex.smul_im, smul_eq_mul]

theorem quaternion_columns_add {n : ℕ} (x y : Matrix (Fin n) (Fin n) (Quaternion ℝ)) :
    quaternionColumns (x+y) = quaternionColumns x + quaternionColumns y := by
  apply Matrix.ext
  intro i j
  simp only [quaternionColumns, quaternionBlocks, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.add_apply]
  cases hi : (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n + n)).symm i <;>
    cases hj : (finSumFinEquiv : Fin n ⊕ Fin n ≃ Fin (n + n)).symm j <;>
    apply Complex.ext <;> simp [neg_add] <;> exact add_comm _ _

end BMSZ.Theory.Paper.JAMS.Family
