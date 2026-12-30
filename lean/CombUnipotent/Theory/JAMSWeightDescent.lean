import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-! # The two outer intervals and descent of a dual weight -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal
open Finset

theorem larger_block_ne {p q : ℕ} (h : 3 ≤ p + q) :
    2 ≤ max p q := by
  by_cases hp : 2 ≤ p
  · exact hp.trans (le_max_left p q)
  · have hp' : p ≤ 1 := by omega
    have hq : 2 ≤ q := by omega
    exact hq.trans (le_max_right p q)

theorem one_side_weight {a t : ℝ} (h : a ≤ |t|) :
    a ≤ t ∨ a ≤ -t := by
  rw [abs_eq_max_neg] at h
  exact le_max_iff.mp h

theorem dual_shift_down {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    (D : Module.End ℂ V) (r : ℝ) (L : V →L[ℂ] ℂ) (hL : ∀ x, L (D x) = (r : ℂ) * L x)
    (R : Module.End ℂ V) (h : D * R - R * D = R) (x : V) :
    L (R (D x)) = ((r - 1 : ℝ) : ℂ) * L (R x) := by
  have h' := congrArg (fun A : Module.End ℂ V => L (A x)) h
  simp only [LinearMap.sub_apply, Module.End.mul_apply, map_sub] at h'
  rw [hL (R x)] at h'
  simp only [Complex.ofReal_sub, Complex.ofReal_one]
  linear_combination h'.symm

end BMSZ.Theory.Paper.JAMS.Minimal
