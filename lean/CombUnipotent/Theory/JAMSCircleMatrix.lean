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

theorem scalar_determinant {ι : Type} [DecidableEq ι] [Fintype ι] (z : ℂ) :
    (Matrix.scalar ι z).det = z ^ Fintype.card ι := by
  change (Matrix.diagonal (fun _ : ι => z)).det = z ^ Fintype.card ι
  rw [Matrix.det_diagonal]
  simp

theorem scalar_entry_tangent {ι : Type} [DecidableEq ι] [Fintype ι] {c : ℝ → ℂ} {w : ℂ}
    (h : HasDerivAt c w 0) (i j : ι) :
    HasDerivAt (fun t ↦ Matrix.scalar ι (c t) i j) ((w • (1 : Matrix ι ι ℂ)) i j) 0 := by
  by_cases hij : i = j
  · subst j
    simpa [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul] using h
  · simpa [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul, hij, Ne.symm hij] using
      (hasDerivAt_const (0 : ℝ) (0 : ℂ))

theorem action_cancel_left {G A : Type} [Group G] [Monoid A] (m : G →* A) (x y : G)
    (h : m x = 1) :
    m (x⁻¹ * y) = m y := by
  have hinv : m x⁻¹ = 1 := by
    calc
      m x⁻¹ = m x⁻¹ * m x := by rw [h, mul_one]
      _ = m (x⁻¹ * x) := (map_mul m x⁻¹ x).symm
      _ = 1 := by simp
  rw [map_mul, hinv, one_mul]

end BMSZ.Theory.Paper.JAMS.ScalarCircle
