import CombUnipotent.Analysis.OpenCellCompactExtensionLine

/-! # Weak smoothness in spanning directions suffices for the Lie differential -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
open Induction Induction.Packing
namespace Extension
variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Set (ℝ → H)}
  {u : E → H}

/-- Finite products of one-parameter subgroups with linear parameters. -/
inductive Product (V : Set (ℝ → H)) : (E → H) → Prop
  | unit : Product V (fun _ ↦ 1)
  | step {u : E → H} (h : Product V u) {d : ℝ → H} (hd : Direction d)
      (hv : d ∈ V) (a : E →L[ℝ] ℝ) : Product V (fun z ↦ u z * d (a z))

omit [IsTopologicalGroup H] in
theorem Product.zero (h : Product V u) : u 0 = 1 := by
  induction h with
  | unit => rfl
  | step _ hd _ _ ih => simp only [map_zero,hd.zero,ih,one_mul]

theorem Product.continuous (h : Product V u) : Continuous u := by
  induction h with
  | unit => exact continuous_const
  | step _ hd _ a ih => exact ih.mul (hd.cont.comp a.continuous)

variable {F : Type*} [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [PolynormableSpace ℂ F] [T2Space F] [CompleteSpace F] [FirstCountableTopology F]
  {W : F → H → ℂ} {ρ : H →* (F →L[ℂ] F)}
  {ev : H → F →L[ℂ] ℂ}
  (hc : ∀ z, Continuous (W z)) (he : ∀ h z, ev h z = W z h)
  (hr : ∀ k h z, W (ρ k z) h = W z (h*k))
  (hw : ∀ d ∈ V, Closure.Smooth (ρ ∘ d))

include hc he hr hw in
theorem Product.derivative (h : Product V u) (x : F) :
    ∃ L : H → E →ₗ[ℝ] ℂ, (∀ Y, ∃ z, ∀ h, L h Y = W z h) ∧
      ∀ h (γ : ℝ → E) Y, γ 0 = 0 → HasDerivAt γ Y 0 →
        HasDerivAt (fun t ↦ W x (h*u (γ t))) (L h Y) 0 := by
  induction h with
  | unit =>
    exact ⟨fun _ ↦ 0,fun _ ↦ ⟨0,fun h ↦ by rw [← he,map_zero]; rfl⟩,
      fun _ _ _ _ _ ↦ hasDerivAt_const _ _⟩
  | @step u hu d hd hv a ih =>
    obtain ⟨L,hL,hγ⟩ := ih
    have hd' : Closure.Weak (ρ ∘ d) := fun y f ↦
      (hw d hv y f).of_le (by simp)
    obtain ⟨T,hT⟩ := hd'.derivative
    have ha (y t) : HasDerivAt (fun s ↦ W x (y*d s)) (W (T x) (y*d t)) t := by
      simpa only [he,hr] using direction_derivative hd hd' hT x (ev y) t
    refine ⟨fun y ↦ L y + a.toLinearMap.smulRight (W (T x) y),fun Y ↦ ?_,?_⟩
    · obtain ⟨z,hz⟩ := hL Y
      refine ⟨z+(a Y : ℂ) • T x,fun y ↦ ?_⟩
      simp only [LinearMap.add_apply,LinearMap.smulRight_apply,
        ContinuousLinearMap.coe_coe,hz,← he,map_add,map_smul,Complex.real_smul,smul_eq_mul]
    · intro y γ Y h0 hh
      have hc' : ContinuousAt (fun t ↦ y*u (γ t)) 0 :=
        continuousAt_const.mul (hu.continuous.continuousAt.comp hh.continuousAt)
      have hs := line_step hd (hc (T x)) ha hc' (hγ y γ Y h0 hh)
        (show a (γ 0) = 0 by rw [h0,map_zero]) (a.hasFDerivAt.comp_hasDerivAt 0 hh)
      simpa only [h0,hu.zero,mul_one,Function.comp_def,mul_assoc,LinearMap.add_apply,
        LinearMap.smulRight_apply,ContinuousLinearMap.coe_coe] using hs

end Extension
end Compact
end BMSZ.Analysis.OpenCell
