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

theorem block_lowers {P Q : Type} [Fintype P] [Fintype Q] {ι : Type} [DecidableEq ι] {A : Type}
    [Ring A] (E : ι → ι → A)
    (he : ∀ u v i j, E u v * E i j - E i j * E u v = (if v = i then E u j else 0) - (if j = u then E i v else 0))
    (a : P → ι) (b : Q → ι) (ha : Function.Injective a) (hab : ∀ i j, a i ≠ b j) (k : P)
    (l : Q) :
    (∑ u, E (a u) (a u)) * E (b l) (a k) - E (b l) (a k) * (∑ u, E (a u) (a u)) = -E (b l) (a k) := by
  classical
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp_rw [he]
  simp only [hab, if_false, zero_sub, ha.eq_iff]
  rw [Finset.sum_neg_distrib]
  congr 1
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq']

theorem opposite_form_weight {V : Type} [AddCommGroup V] [Module ℂ V] (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (D : Module.End ℂ V) (r : ℝ) (h : ∀ x y, B x (D y) = (r : ℂ) * B x y) (x y : V) :
    B x ((-D) y) = ((-r : ℝ) : ℂ) * B x y := by
  rw [LinearMap.neg_apply, map_neg, h, Complex.ofReal_neg, neg_mul]

end BMSZ.Theory.Paper.JAMS.Minimal
