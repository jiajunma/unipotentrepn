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

/-! # Shifts and adjoints for the partial trace -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal
open Finset

theorem trace_adjoint {P : Type} [Fintype P] {V : Type} [AddCommGroup V] [Module ℂ V]
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (E : P → Module.End ℂ V) (h : ∀ i x y, B (E i x) y = B x (E i y))
    (x y : V) :
    B ((∑ i, E i) x) y = B x ((∑ i, E i) y) := by
  simp only [LinearMap.sum_apply, map_sum, h]

theorem opposite_dual_weight {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    (L : V →L[ℂ] ℂ) (D : Module.End ℂ V) (r : ℝ) (h : ∀ x, L (D x) = (r : ℂ) * L x) (x : V) :
    L ((-D) x) = ((-r : ℝ) : ℂ) * L x := by
  rw [LinearMap.neg_apply, map_neg, h, Complex.ofReal_neg, neg_mul]

end BMSZ.Theory.Paper.JAMS.Minimal
