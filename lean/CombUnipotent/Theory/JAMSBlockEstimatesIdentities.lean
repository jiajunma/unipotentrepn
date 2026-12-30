import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! # The compact trace estimate from nonnegative diagonal values -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Minimal
open Finset
open scoped ComplexConjugate

theorem nonnegative_diagonal_le {ι : Type} [Fintype ι] (f : ι → ι → ℝ) (hf : ∀ i j, 0 ≤ f i j) :
    (∑ i, f i i) ≤ ∑ i, ∑ j, f i j := by
  apply Finset.sum_le_sum
  intro i hi
  exact Finset.single_le_sum (fun j _ => hf i j) (Finset.mem_univ i)

theorem block_weight_square {V : Type} [AddCommGroup V] [Module ℂ V] (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (D : Module.End ℂ V) (r : ℝ) (hr : ∀ x y, B x (D y) = (r : ℂ) * B x y) (m : ℕ) (x : V) :
    (B x ((D * D - ((m : ℂ) * (m - 1 : ℂ) / 4) • (1 : Module.End ℂ V)) x)).re =
      (r ^ 2 - (m : ℝ) * (m - 1 : ℝ) / 4) * (B x x).re := by
  have hc : ((m : ℂ) * (m - 1 : ℂ) / 4) = (((m : ℝ) * (m - 1 : ℝ) / 4 : ℝ) : ℂ) := by push_cast; ring
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, Module.End.one_apply, map_sub, map_smul, smul_eq_mul]
  rw [hr, hr, hc]
  simp [Complex.mul_re]
  ring

end BMSZ.Theory.Paper.JAMS.Minimal
