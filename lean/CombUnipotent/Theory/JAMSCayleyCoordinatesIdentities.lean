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

theorem coordinate_product {C D : Matrix (Fin 2) (Fin 2) ℂ} (h : D * C = 1)
    (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    C * (X * Y) * D = C * X * D * (C * Y * D) := by
  rw [← mul_assoc C X Y, mul_assoc C Y D, mul_assoc (C * X) D (C * (Y * D)),
    ← mul_assoc D C (Y * D), h, one_mul, mul_assoc (C * X) Y D]

theorem coordinate_determinant {C D : Matrix (Fin 2) (Fin 2) ℂ} (h : C * D = 1)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (C * X * D).det = X.det := by rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm C.det X.det D.det, ← Matrix.det_mul C D, h, Matrix.det_one, one_mul]

theorem scalar_pairing (K X : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    Xᴴ * (z • K) * X = z • (Xᴴ * K * X) := by
  rw [Matrix.mul_smul, Matrix.smul_mul]

end BMSZ.Theory.Paper.JAMS.RankTwo
