import CombUnipotent.Theory.JAMSColumnsLinear
import CombUnipotent.Theory.JAMSColumnPairs

/-! # Complex span in the exact quaternionic block convention -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis
open scoped ComplexConjugate Matrix.Norms.Operator

theorem quaternion_columns_decompose {n : ℕ} (Z : Mat (n+n)) :
    ∃ x y : Matrix (Fin n) (Fin n) (Quaternion ℝ), quaternionColumns x + Complex.I •
      quaternionColumns y = Z := by
  obtain ⟨A, B, C, D, hZ⟩ := complex_four_blocks Z
  obtain ⟨a, c, hA, hD⟩ := conjugate_pair A D
  obtain ⟨b, d, hB, hC⟩ := conjugate_pair (-B) C
  obtain ⟨x, hx⟩ := quaternion_columns_onto_blocks a b
  obtain ⟨y, hy⟩ := quaternion_columns_onto_blocks c d
  refine ⟨x, y, ?_⟩
  rw [hx, hy, quaternion_blocks_pair, hA, hD, hB, hC]
  simpa only [neg_neg] using hZ

theorem quaternion_columns_injective (n : ℕ) :
    Function.Injective (quaternionColumns (n := n)) := by
  intro x y h
  unfold quaternionColumns quaternionBlocks at h
  have h' := (Matrix.reindex finSumFinEquiv finSumFinEquiv :
      Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ ≃ Mat (n + n)).injective h
  have hblocks := Matrix.fromBlocks_inj.mp h'
  have ha := hblocks.1
  have hb := neg_injective hblocks.2.1
  apply Matrix.ext
  intro i j
  apply Quaternion.ext
  · exact congrArg Complex.re (congrArg (fun M : Mat n => M i j) ha)
  · exact congrArg Complex.im (congrArg (fun M : Mat n => M i j) ha)
  · exact congrArg Complex.re (congrArg (fun M : Mat n => M i j) hb)
  · exact congrArg Complex.im (congrArg (fun M : Mat n => M i j) hb)

end BMSZ.Theory.Paper.JAMS.Family
