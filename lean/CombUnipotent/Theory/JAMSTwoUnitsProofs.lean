import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Module

/-! # The trace Casimir and the real matrix units in size two -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo
open Matrix

theorem diagonal_square {V : Type} [AddCommGroup V] [Module ℂ V] (A B : Module.End ℂ V)
    (hz : A + B = 0) (v : V) :
    (A - B) ((A - B) v) = (2 : ℂ) • (A (A v) + B (B v)) := by
  have h : B = -A := eq_neg_of_add_eq_zero_left (by rw [add_comm, hz])
  subst B
  simp only [LinearMap.sub_apply, LinearMap.neg_apply, map_sub, map_neg]
  module

theorem partition_of_two (xs : List ℕ) (hs : xs.sum = 2) (hp : ∀ x ∈ xs, 0 < x)
    (hl : 2 ≤ xs.length) :
    xs = [1, 1] := by
  cases xs with
  | nil => simp at hl
  | cons a xs =>
    cases xs with
    | nil => simp at hl
    | cons b ys =>
      have ha : 0 < a := hp a (by simp)
      have hb : 0 < b := hp b (by simp)
      cases ys with
      | nil =>
        simp at hs
        have ha' : a = 1 := by omega
        have hb' : b = 1 := by omega
        simp [ha', hb']
      | cons c zs =>
        have hc : 0 < c := hp c (by simp)
        simp only [List.sum_cons] at hs
        omega

theorem split_diagonal_units :
    (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) = (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℝ) - (Matrix.single 1 1 1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.single_apply]

theorem shift_polynomial (t q x y : ℝ) (m : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hq : 0 ≤ q)
    (hb : x ≤ 5 * Real.exp t) (hs : y ≤ x ^ m * q) :
    Real.exp t * y ≤ (5 ^ m * q) * Real.exp (((m : ℝ) + 1) * t) := by
  have h : y ≤ (5 * Real.exp t) ^ m * q :=
    hs.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hb m) hq)
  calc
    Real.exp t * y ≤ Real.exp t * ((5 * Real.exp t) ^ m * q) :=
      mul_le_mul_of_nonneg_left h (Real.exp_pos t).le
    _ = (5 ^ m * q) * Real.exp (((m : ℝ) + 1) * t) := by
      rw [add_mul, one_mul, Real.exp_add, Real.exp_nat_mul, mul_pow]
      ring

end BMSZ.Theory.Paper.JAMS.RankTwo
