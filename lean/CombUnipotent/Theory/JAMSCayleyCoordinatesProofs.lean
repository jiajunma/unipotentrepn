import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Transport of a determinant and a Hermitian pairing by conjugation -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo
open Matrix
open scoped ComplexConjugate

theorem coordinate_isometry {C D J X : Matrix (Fin 2) (Fin 2) ℂ} (h : C * D = 1)
    (he : Xᴴ * (Cᴴ * J * C) * X = Cᴴ * J * C) :
    (C * X * D)ᴴ * J * (C * X * D) = J := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  calc
    _ = Dᴴ * (Xᴴ * (Cᴴ * J * C) * X) * D := by
      simp only [mul_assoc]
    _ = Dᴴ * (Cᴴ * J * C) * D := by rw [he]
    _ = (C * D)ᴴ * J * (C * D) := by
      rw [Matrix.conjTranspose_mul]
      simp only [mul_assoc]
    _ = J := by rw [h, Matrix.conjTranspose_one, one_mul, mul_one]

theorem cancel_imaginary_pairing {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (h : (2 * Complex.I) • A = (2 * Complex.I) • B) :
    A = B := by
  ext i j
  have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i j) h
  change (2 * Complex.I) * A i j = (2 * Complex.I) * B i j at hij
  exact mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) Complex.I_ne_zero) hij

end BMSZ.Theory.Paper.JAMS.RankTwo
