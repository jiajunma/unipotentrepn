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

/-! # The conjugated split diagonal and the real determinant -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo
open Matrix
open scoped ComplexConjugate

theorem cayley_entry_height {a b : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ b) (hab : b ≤ a) :
    1 + ∑ i : Fin 2, ∑ j : Fin 2, (‖(!![(((a+b)/2 : ℝ) : ℂ), (((a-b)/2 : ℝ) : ℂ); (((a-b)/2 : ℝ) : ℂ), (((a+b)/2 : ℝ) : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ) i j‖ + ‖(!![(((b+a)/2 : ℝ) : ℂ), (((b-a)/2 : ℝ) : ℂ); (((b-a)/2 : ℝ) : ℂ), (((b+a)/2 : ℝ) : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ) i j‖) ≤ 5 * a := by
  have h1 : 0 ≤ (a + b) / 2 := by linarith
  have h2 : 0 ≤ (a - b) / 2 := by linarith
  have h3 : 0 ≤ (b + a) / 2 := by linarith
  have h4 : (b - a) / 2 ≤ 0 := by linarith
  simp only [Fin.sum_univ_two]
  change 1 + ((‖(((a + b) / 2 : ℝ) : ℂ)‖ + ‖(((b + a) / 2 : ℝ) : ℂ)‖ +
    (‖(((a - b) / 2 : ℝ) : ℂ)‖ + ‖(((b - a) / 2 : ℝ) : ℂ)‖)) +
    ((‖(((a - b) / 2 : ℝ) : ℂ)‖ + ‖(((b - a) / 2 : ℝ) : ℂ)‖) +
    (‖(((a + b) / 2 : ℝ) : ℂ)‖ + ‖(((b + a) / 2 : ℝ) : ℂ)‖))) ≤ 5 * a
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1,
    abs_of_nonneg h2, abs_of_nonneg h3, abs_of_nonpos h4]
  linarith

theorem lower_determinant_real (t : ℝ) :
    (!![1, 0; t, 1] : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
  simp [Matrix.det_fin_two_of]

theorem recovered_determinant (A : Matrix (Fin 2) (Fin 2) ℂ) (hd : A.det = 1)
    (he : Matrix.of (fun i j ↦ ((A i j).re : ℂ)) = A) :
    (Matrix.of (fun i j ↦ (A i j).re)).det = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_one, ← hd, ← he]
  simp [Matrix.det_fin_two, Matrix.of_apply]

theorem coordinate_continuity (C D : Matrix (Fin 2) (Fin 2) ℂ) :
    Continuous (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ C * X * D) := by
  exact (continuous_const.mul continuous_id).mul continuous_const

end BMSZ.Theory.Paper.JAMS.RankTwo
