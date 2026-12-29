import CombUnipotent.Theory.JAMSColumns
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! # Reconstruction from conjugate pairs of complex blocks -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis
open scoped ComplexConjugate Matrix.Norms.Operator

theorem quaternion_blocks_pair {n : ℕ} (a b c d : Mat n) :
    quaternionBlocks a b + Complex.I • quaternionBlocks c d = Matrix.reindex finSumFinEquiv
      finSumFinEquiv (Matrix.fromBlocks (a + Complex.I • c) (-(b + Complex.I • d)) (b.map conj +
      Complex.I • d.map conj) (a.map conj + Complex.I • c.map conj)) := by
  let E : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ ≃ₗ[ℂ] Mat (n+n) :=
    Matrix.reindexLinearEquiv ℂ ℂ finSumFinEquiv finSumFinEquiv
  change E (Matrix.fromBlocks a (-b) (b.map conj) (a.map conj)) +
      Complex.I • E (Matrix.fromBlocks c (-d) (d.map conj) (c.map conj)) =
    E (Matrix.fromBlocks (a + Complex.I • c) (-(b + Complex.I • d))
      (b.map conj + Complex.I • d.map conj) (a.map conj + Complex.I • c.map conj))
  rw [← map_smul, ← map_add]
  refine congrArg (fun M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ ↦ E M) ?_
  simp only [Matrix.fromBlocks_smul, Matrix.fromBlocks_add, smul_neg, neg_add]

theorem conjugate_pair {n : ℕ} (X Y : Mat n) :
    ∃ a b : Mat n, a + Complex.I • b = X ∧ a.map conj + Complex.I • b.map conj = Y := by
  refine ⟨(1 / 2 : ℂ) • (X + Y.map conj),
    (-Complex.I / 2) • (X - Y.map conj), ?_, ?_⟩
  · apply Matrix.ext
    intro i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.map_apply, smul_eq_mul]
    linear_combination (-(X i j - conj (Y i j)) / 2) * Complex.I_sq
  · apply Matrix.ext
    intro i j
    have hc : conj (2 : ℂ) = 2 := by
      rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]
    have hY : conj (conj (Y i j)) = Y i j := by simp
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.map_apply, smul_eq_mul, map_mul, map_add, map_sub,
      map_div₀, map_neg, map_one, hc, Complex.conj_I, hY]
    linear_combination ((conj (X i j) - Y i j) / 2) * Complex.I_sq

theorem complex_four_blocks {n : ℕ} (X : Mat (n+n)) :
    ∃ A B C D : Mat n, Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A B C D)
      = X := by
  obtain ⟨Y, hY⟩ := (Matrix.reindex finSumFinEquiv finSumFinEquiv :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ ≃ Mat (n+n)).surjective X
  refine ⟨Y.toBlocks₁₁, Y.toBlocks₁₂, Y.toBlocks₂₁, Y.toBlocks₂₂, ?_⟩
  rw [Matrix.fromBlocks_toBlocks]
  exact hY

end BMSZ.Theory.Paper.JAMS.Family
