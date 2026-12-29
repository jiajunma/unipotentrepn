import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.ContinuousMap.Algebra

/-! # Inner products and weak compact derivatives -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.CompactRow
open scoped ComplexConjugate InnerProductSpace

theorem inner_diagonal_sign {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (x : H) :
    0 ≤ (⟪x, x⟫_ℂ).re ∧ (⟪x, x⟫_ℂ).im = 0 := by
  rw [inner_self_eq_norm_sq_to_K]
  change 0 ≤ ((‖x‖ : ℂ) ^ 2).re ∧ ((‖x‖ : ℂ) ^ 2).im = 0
  rw [← Complex.ofReal_pow]
  exact ⟨sq_nonneg ‖x‖, rfl⟩

theorem inner_pullback_eigen {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : V →L[ℂ] H)
    (D : Module.End ℂ V) (r : ℂ) (hr : ∀ y, T (D y) = r • T y) (x y : V) :
    ⟪T x, T (D y)⟫_ℂ = r * ⟪T x, T y⟫_ℂ := by
  rw [hr y, inner_smul_right]

theorem reverse_conjugate_deriv (f : ℝ → ℂ) (a : ℂ) (hf : HasDerivAt f a 0) :
    HasDerivAt (fun t ↦ conj (f (-t))) (-conj a) 0 := by
  have ht : HasDerivAt (fun t : ℝ ↦ -t) (-1) 0 :=
    (-ContinuousLinearMap.id ℝ ℝ).hasDerivAt
  have hf' : HasDerivAt f a (-(0 : ℝ)) := by
    rw [neg_zero]
    exact hf
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (-t)) (-a) 0 := by
    simpa only [Function.comp_def, neg_one_smul] using
      hf'.scomp (0 : ℝ) (h := fun t : ℝ ↦ -t) ht
  rw [← map_neg]
  exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hcomp

theorem continuous_slice {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hc : Continuous (fun z : V × V ↦ B z.1 z.2)) (x : V) :
    ∃ l : V →L[ℂ] ℂ, ∀ y, l y = B x y := by
  have h : Continuous (fun y : V ↦ (x, y)) :=
    continuous_const.prodMk continuous_id
  exact ⟨⟨B x, hc.comp h⟩, fun y ↦ rfl⟩

end BMSZ.Theory.Paper.JAMS.CompactRow
