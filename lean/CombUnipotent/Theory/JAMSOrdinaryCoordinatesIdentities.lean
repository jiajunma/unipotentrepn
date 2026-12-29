import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Module

/-! # Signed roots and one full turn of a coordinate circle -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal
open Matrix Real
open scoped Matrix.Norms.Operator

theorem two_in_one_block (p q : ℕ) (h : 3 ≤ p + q) :
    ∃ i j : Fin p ⊕ Fin q, i ≠ j ∧ (Sum.elim (fun _ ↦ (1 : ℂ)) (fun _ ↦ -1)) i = (Sum.elim (fun _ ↦ (1 : ℂ)) (fun _ ↦ -1)) j := by
  by_cases hp : 2 ≤ p
  · refine ⟨Sum.inl ⟨0, by omega⟩, Sum.inl ⟨1, by omega⟩, ?_, rfl⟩
    simp
  · have hq : 2 ≤ q := by omega
    refine ⟨Sum.inr ⟨0, by omega⟩, Sum.inr ⟨1, by omega⟩, ?_, rfl⟩
    simp

theorem root_imaginary_skew {ι : Type} [DecidableEq ι] (i j : ι) :
    (Complex.I • ((single i j 1 : Matrix ι ι ℂ) + (single j i 1 : Matrix ι ι ℂ)))ᴴ = -(Complex.I • ((single i j 1 : Matrix ι ι ℂ) + (single j i 1 : Matrix ι ι ℂ))) := by rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_single, Matrix.conjTranspose_single, star_one, Complex.star_def, Complex.conj_I, neg_smul, add_comm]

end BMSZ.Theory.Paper.JAMS.Minimal
