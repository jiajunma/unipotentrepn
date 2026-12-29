import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! # The shifted square and upper triangular relations in a left ideal -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Quadratic
open Finset

theorem shifted_square (l r : ℤ) :
    (((l - r : ℤ) : ℂ) / 2) ^ 2 + (r : ℂ) * (((l - r : ℤ) : ℂ) / 2) = (((l ^ 2 : ℤ) : ℂ) - ((r ^ 2 : ℤ) : ℂ)) / 4 := by
  push_cast
  ring

theorem left_sum {R : Type} [Ring R] [Algebra ℂ R] (I : Submodule R R) {ι : Type} [Fintype ι]
    (x : ι → R) (s : ι → ℂ) (h : ∀ i, x i - algebraMap ℂ R (s i) ∈ I) :
    (∑ i, x i) - algebraMap ℂ R (∑ i, s i) ∈ I := by
  classical
  have hsum : (∑ i, (x i - algebraMap ℂ R (s i))) ∈ I := by
    apply Submodule.sum_mem
    intro i hi
    exact h i
  rw [Finset.sum_sub_distrib] at hsum
  rw [map_sum]
  exact hsum

theorem ideal_scalar_action {R : Type} [Ring R] [Algebra ℂ R] (I : Submodule R R) {V : Type}
    [AddCommGroup V] [Module ℂ V] (d : R →ₐ[ℂ] Module.End ℂ V) (x : R) (s : ℂ)
    (hk : ∀ u ∈ I, ∀ v, d u v = 0) (hx : x - algebraMap ℂ R s ∈ I) (v : V) :
    d x v = s • v := by
  have h := hk (x - algebraMap ℂ R s) hx v
  rw [map_sub] at h
  simp only [LinearMap.sub_apply] at h
  have hs : d (algebraMap ℂ R s) v = s • v := by
    rw [d.commutes s, Algebra.algebraMap_eq_smul_one]
    simp
  rw [hs] at h
  exact sub_eq_zero.mp h

end BMSZ.Theory.Paper.JAMS.Quadratic
