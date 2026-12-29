import Mathlib.Algebra.Lie.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Extending matrix unit relations and evaluating an upper triangular sum -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal
open Matrix

theorem entry_linear_smul {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (E : Fin n → Fin n → V) (x : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) :
    (∑ i, ∑ j, (c • x) i j • E i j) = c • (∑ i, ∑ j, x i j • E i j) := by
  simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

theorem bracket_on_expansions {n : ℕ} {L M : Type} [LieRing L] [LieAlgebra ℂ L] [LieRing M]
    [LieAlgebra ℂ M] (f : L →ₗ[ℂ] M) (e : Fin n → Fin n → L)
    (h : ∀ i j k l, f ⁅e i j, e k l⁆ = ⁅f (e i j), f (e k l)⁆) (a b : Fin n → Fin n → ℂ) :
    f ⁅∑ i, ∑ j, a i j • e i j, ∑ i, ∑ j, b i j • e i j⁆ = ⁅f (∑ i, ∑ j, a i j • e i j), f (∑ i, ∑ j, b i j • e i j)⁆ := by simp only [map_sum, map_smul, sum_lie, lie_sum, smul_lie, lie_smul, h]

theorem cyclic_unit_nonzero {A : Type} [Ring A] [Algebra ℂ A] {V : Type} [AddCommGroup V]
    [Module ℂ V] (d : A →ₐ[ℂ] Module.End ℂ V) (v : V) (h : v ≠ 0) :
    d 1 (d 1 v) ≠ 0 := by simpa only [map_one, Module.End.one_apply] using h

end BMSZ.Theory.Paper.JAMS.Minimal
