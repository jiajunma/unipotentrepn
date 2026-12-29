import Mathlib.Algebra.Lie.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Extending matrix unit relations and evaluating an upper triangular sum -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal
open Matrix

theorem entry_linear_single {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (E : Fin n → Fin n → V) (a b : Fin n) :
    (∑ i, ∑ j, (Matrix.single a b (1 : ℂ)) i j • E i j) = E a b := by
  simp [Matrix.single_apply, ite_and, ite_smul, Finset.sum_ite_irrel,
    Finset.sum_ite_eq, Finset.sum_ite_eq']

theorem upper_action_sum {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (E : Fin n → Fin n → Module.End ℂ V) (v : V) (w : Fin n → ℂ) (hd : ∀ i, E i i v = w i • v)
    (hu : ∀ i j, i < j → E i j v = 0) (x : Matrix (Fin n) (Fin n) ℂ)
    (hx : ∀ i j, j < i → x i j = 0) :
    (∑ i, ∑ j, x i j • E i j) v = (∑ i, w i * x i i) • v := by
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · rw [hd i, smul_smul, mul_comm]
  · intro j _ hji
    rcases lt_or_gt_of_ne hji with h | h
    · rw [hx i j h, zero_smul]
    · rw [hu i j h, smul_zero]
  · intro h
    exact (h (Finset.mem_univ i)).elim

theorem remaining_weight (m i : ℕ) :
    ((((m : ℤ) - 1 - 2 * i) - ((m : ℤ) + 1 - 1 - 2 * (i + 1)) : ℤ) : ℂ) / 2 = 0 + 1 / 2 := by
  push_cast
  ring

end BMSZ.Theory.Paper.JAMS.Minimal
