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

theorem coordinate_recovery {C D : Matrix (Fin 2) (Fin 2) ℂ} (h : D * C = 1)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    D * (C * X * D) * C = X := by
  calc
    D * (C * X * D) * C = (D * C) * X * (D * C) := by
      simp only [mul_assoc]
    _ = X := by
      simp only [h, one_mul, mul_one]

theorem coordinate_isometry_back {C D J X : Matrix (Fin 2) (Fin 2) ℂ} (h : C * D = 1)
    (he : Xᴴ * J * X = J) :
    (D * X * C)ᴴ * (Cᴴ * J * C) * (D * X * C) = Cᴴ * J * C := by
  have hDC : Dᴴ * Cᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, h, Matrix.conjTranspose_one]
  calc
    (D * X * C)ᴴ * (Cᴴ * J * C) * (D * X * C) =
        Cᴴ * Xᴴ * (Dᴴ * Cᴴ) * J * (C * D) * X * C := by
      simp only [Matrix.conjTranspose_mul, mul_assoc]
    _ = Cᴴ * Xᴴ * J * X * C := by
      rw [hDC, h]
      simp only [mul_one, one_mul]
    _ = Cᴴ * (Xᴴ * J * X) * C := by
      simp only [mul_assoc]
    _ = Cᴴ * J * C := by
      rw [he]

end BMSZ.Theory.Paper.JAMS.RankTwo
