import Mathlib.Algebra.Lie.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Extending matrix unit relations and evaluating an upper triangular sum -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal
open Matrix

theorem entry_linear_add {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (E : Fin n → Fin n → V) (x y : Matrix (Fin n) (Fin n) ℂ) :
    (∑ i, ∑ j, (x + y) i j • E i j) = (∑ i, ∑ j, x i j • E i j) + ∑ i, ∑ j, y i j • E i j := by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]

theorem leading_weight (m : ℕ) :
    (((0 : ℤ) - ((m : ℤ) + 1 - 1 - 2 * 0) : ℤ) : ℂ) / 2 = -((m : ℂ) + 1) / 2 + 1 / 2 := by
  push_cast
  ring

theorem span_kills_vector {A : Type} [Ring A] [Algebra ℂ A] {V : Type} [AddCommGroup V]
    [Module ℂ V] (d : A →ₐ[ℂ] Module.End ℂ V) (v : V) (S : Set A) (h : ∀ a ∈ S, d a v = 0)
    (u : A) (hu : u ∈ Submodule.span A S) :
    d u v = 0 := by
  induction hu using Submodule.span_induction with
  | mem a ha => exact h a ha
  | zero => simp
  | add x y hx hy ihx ihy =>
      rw [map_add, LinearMap.add_apply, ihx, ihy, add_zero]
  | smul a x hx ih =>
      rw [smul_eq_mul, map_mul, Module.End.mul_apply, ih, map_zero]

end BMSZ.Theory.Paper.JAMS.Minimal
