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

theorem block_raises {P Q : Type} [Fintype P] [Fintype Q] {ι : Type} [DecidableEq ι] {A : Type}
    [Ring A] (E : ι → ι → A)
    (he : ∀ u v i j, E u v * E i j - E i j * E u v = (if v = i then E u j else 0) - (if j = u then E i v else 0))
    (a : P → ι) (b : Q → ι) (ha : Function.Injective a) (hab : ∀ i j, a i ≠ b j) (k : P)
    (l : Q) :
    (∑ u, E (a u) (a u)) * E (a k) (b l) - E (a k) (b l) * (∑ u, E (a u) (a u)) = E (a k) (b l) := by
  classical
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp_rw [he]
  have h : ∀ u : P, b l ≠ a u := fun u => (hab u l).symm
  simp [ha.eq_iff, h]

theorem nonzero_first_factor {P Q : Type} [Fintype P] [Fintype Q] {V : Type} [AddCommGroup V]
    [Module ℂ V] [TopologicalSpace V] (L : V →L[ℂ] ℂ) (R F : P → Q → Module.End ℂ V) (v : V)
    (h : L ((∑ i, ∑ j, R i j * F i j) v) ≠ 0) :
    ∃ i j x, L (R i j x) ≠ 0 := by
  classical
  by_contra hcon
  have hz : ∀ i j x, L (R i j x) = 0 := by
    intro i j x
    by_contra hx
    exact hcon ⟨i, j, x, hx⟩
  apply h
  simp only [LinearMap.sum_apply, Module.End.mul_apply, map_sum]
  exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => hz i j (F i j v)

end BMSZ.Theory.Paper.JAMS.Minimal
