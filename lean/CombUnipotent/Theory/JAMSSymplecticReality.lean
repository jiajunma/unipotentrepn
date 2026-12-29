import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Abel

/-! # The signed real form and the two skew adjoints -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal
open Matrix
open scoped ComplexConjugate

theorem skew_imaginary_sum {ι : Type} (X Y : Matrix ι ι ℂ) (h : Xᴴ = Y) (k : Yᴴ = X) :
    (Complex.I • (X + Y))ᴴ = -(Complex.I • (X + Y)) := by
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, h, k,
    Complex.star_def, Complex.conj_I, neg_smul, add_comm Y X]

theorem fixed_difference {ι : Type} (r : Matrix ι ι ℂ → Matrix ι ι ℂ)
    (hr : ∀ X Y, r (X - Y) = r X - r Y) (X Y : Matrix ι ι ℂ) (h : r X = -Y) (k : r Y = -X) :
    r (X - Y) = X - Y := by
  rw [hr X Y, h, k]
  abel

theorem involutive_index_swap {ι κ : Type} (e : ι ⊕ ι ≃ κ) (i : κ) :
    e (Sum.swap (e.symm (e (Sum.swap (e.symm i))))) = i := by simp [Sum.swap_swap]

end BMSZ.Theory.Paper.JAMS.Minimal
