import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Abel

/-! # The signed real form and the two skew adjoints -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal
open Matrix
open scoped ComplexConjugate

theorem skew_difference {ι : Type} (X Y : Matrix ι ι ℂ) (h : Xᴴ = Y) (k : Yᴴ = X) :
    (X - Y)ᴴ = -(X - Y) := by rw [Matrix.conjTranspose_sub, h, k, neg_sub]

theorem twisted_compact_unit {ι : Type} (X Y : Matrix ι ι ℂ) (a : ℂ) (ha : a * a = 1)
    (hr : conj a = a) :
    a • X - conj a • (a • Y) = -(Y - a • X) := by rw [hr, smul_smul, ha, one_smul, neg_sub]

end BMSZ.Theory.Paper.JAMS.Minimal
