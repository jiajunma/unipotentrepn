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

theorem choose_large_weight {p q : ℕ} {r : ℝ} (hn : 3 ≤ p + q) (hp : 2 ≤ p → (p : ℝ) / 2 ≤ |r|)
    (hq : 2 ≤ q → (q : ℝ) / 2 ≤ |-r|) :
    ((max p q : ℕ) : ℝ) / 2 ≤ |r| := by
  by_cases h : p ≤ q
  · rw [max_eq_right h]
    simpa only [abs_neg] using hq (by omega)
  · rw [max_eq_left (le_of_not_ge h)]
    exact hp (by omega)

theorem half_larger_one {p q : ℕ} (h : 2 ≤ max p q) :
    1 ≤ ((max p q : ℕ) : ℝ) / 2 := by
  have h' : (2 : ℝ) ≤ ((max p q : ℕ) : ℝ) := by exact_mod_cast h
  linarith only [h']

theorem descend_interval (P : ℝ → Prop) {a : ℝ} (hs : ∀ t, a < t → P t → a ≤ t - 1 ∧ P (t - 1))
    {r : ℝ} (hr : a ≤ r) (hp : P r) :
    P a := by
  obtain ⟨n, hn⟩ := exists_nat_gt (r - a)
  induction n generalizing r with
  | zero =>
    rw [Nat.cast_zero] at hn
    linarith
  | succ n ih =>
    rw [Nat.cast_succ] at hn
    rcases hr.eq_or_lt with h | h
    · exact h.symm ▸ hp
    · obtain ⟨hr', hp'⟩ := hs r h hp
      exact ih hr' hp' (by linarith)

theorem dual_product {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    (D : Module.End ℂ V) (r : ℝ) (L : V →L[ℂ] ℂ) (hL : ∀ x, L (D x) = (r : ℂ) * L x) (p q : ℕ)
    (x : V) :
    L ((-((D - ((p : ℂ) / 2) • 1) * (D - ((q : ℂ) / 2) • 1))) x) =
      -(((r : ℂ) - p / 2) * ((r : ℂ) - q / 2) * L x) := by
  simp only [LinearMap.neg_apply, Module.End.mul_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, Module.End.one_apply, map_neg, map_sub, map_smul,
    hL, smul_eq_mul]
  ring

end BMSZ.Theory.Paper.JAMS.Minimal
