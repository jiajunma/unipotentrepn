import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Ring

/-! # Half weights and the finite trace identity -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal
open scoped Real

theorem positive_half_return :
    Complex.exp ((((2 * π : ℝ) : ℂ)) * -(Complex.I * (1 / 2))) = -1 := by
  have h : (((2 * π : ℝ) : ℂ) * -(Complex.I * (1 / 2))) = -((π : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h]
  simpa using Complex.exp_neg_pi_mul_I

theorem shifted_factor_injective {V : Type} [AddCommGroup V] [Module ℂ V] (A : Module.End ℂ V)
    (a : ℂ) (h : ∀ v, A v = a • v → v = 0) :
    Function.Injective (A - a • (1 : Module.End ℂ V)) := by
  intro x y hxy
  have hxy' : A x - a • x = A y - a • y := by
    simpa using hxy
  have hdiff : A (x - y) = a • (x - y) := by
    rw [map_sub, smul_sub]
    calc
      A x - A y = ((A x - a • x) - (A y - a • y)) + (a • x - a • y) := by
        abel
      _ = a • x - a • y := by
        rw [hxy']
        simp
  have hz : x - y = 0 := h (x - y) hdiff
  exact sub_eq_zero.mp hz

end BMSZ.Theory.Paper.JAMS.Minimal
