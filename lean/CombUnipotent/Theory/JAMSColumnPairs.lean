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

end BMSZ.Theory.Paper.JAMS.Family
