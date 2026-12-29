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

theorem entry_reindex {ι : Type} [DecidableEq ι] {κ : Type} [DecidableEq κ] (e : ι ≃ κ)
    (i j : ι) :
    Matrix.reindex e e (single i j 1 : Matrix ι ι ℂ) = Matrix.single (e i) (e j) 1 := by
  ext a b
  change Matrix.single i j (1 : ℂ) (e.symm a) (e.symm b) =
    Matrix.single (e i) (e j) (1 : ℂ) a b
  simp [Matrix.single_apply, e.symm_apply_eq, e.eq_symm_apply]

end BMSZ.Theory.Paper.JAMS.Minimal
