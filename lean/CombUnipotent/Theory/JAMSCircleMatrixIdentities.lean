import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Scalar matrices and cancellation in the two coordinates -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.ScalarCircle
open Matrix
open scoped ComplexConjugate

theorem scalar_preserves {ι : Type} [DecidableEq ι] [Fintype ι] (A : Matrix ι ι ℂ) (z : ℂ)
    (h : conj z * z = 1) :
    (z • (1 : Matrix ι ι ℂ))ᴴ * A * (z • (1 : Matrix ι ι ℂ)) = A := by
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  change (star z • (1 : Matrix ι ι ℂ)) * A * (z • (1 : Matrix ι ι ℂ)) = A
  have step1 : (star z • (1 : Matrix ι ι ℂ)) * A = star z • A := by
    rw [smul_mul_assoc, one_mul]
  have step2 : (star z • A) * (z • (1 : Matrix ι ι ℂ)) = (star z * z) • A := by
    rw [smul_mul_assoc, mul_smul_comm, mul_one, smul_smul]
  rw [step1, step2]
  have h1 : star z * z = 1 := h
  rw [h1, one_smul]

theorem unit_value_cancel {G : Type} [Group G] (m : G →* ℂ) (x y : G) (h : m x = m y) :
    m (x⁻¹ * y) = 1 := by
  rw [map_mul, ← h, ← map_mul, inv_mul_cancel, map_one]

end BMSZ.Theory.Paper.JAMS.ScalarCircle
