import CombUnipotent.Analysis.OpenCellCompactExtensionCriterion

/-! # Invariant derivatives control full Euclidean differentials -/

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
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : H → ℂ}
open Asymptotics

theorem first_linear {g : E → ℂ} (hg : ContinuousAt g 0) (a : E →L[ℝ] ℝ) :
    HasFDerivAt (fun z ↦ a z • g z) (a.smulRight (g 0)) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have h : (fun z ↦ g z - g 0) =o[𝓝 (0 : E)] fun _ ↦ (1 : ℝ) :=
    (isLittleO_one_iff ℝ).mpr (by simpa only [sub_self] using hg.tendsto.sub_const (g 0))
  apply IsLittleO.of_norm_right
  simpa only [zero_add,map_zero,zero_smul,sub_zero,ContinuousLinearMap.smulRight_apply,
    smul_sub,smul_eq_mul,mul_one] using
    (a.isBigO_id (𝓝 0)).norm_right.smul_isLittleO h

omit [IsTopologicalGroup H] in
theorem order.continuous {n : ℕ} (h : order V f n) : Continuous f := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

omit [IsTopologicalGroup H] in
theorem Direction.full {d : ℝ → H} (hd : Direction d) {g : H → ℂ}
    (h : ∀ x, HasDerivAt (fun t ↦ f (x*d t)) (g x) 0) (x t) :
    HasDerivAt (fun s ↦ f (x*d s)) (g (x*d t)) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simpa only [hd.zero,hd.add,mul_one,zero_add,mul_assoc] using!
    (h (x*d t)).tendsto_slope_zero

theorem Product.first {n : ℕ} (h : Product V u) (hf : order V f (n+1)) (x : X → H)
    (hx : ∀ g, order V g n → ContDiff ℝ n (g ∘ x)) :
    ∃ L : H → E →L[ℝ] ℂ, ContDiff ℝ n (L ∘ x) ∧
      ∀ y, HasFDerivAt (fun z ↦ f (y*u z)) (L y) 0 := by
  induction h with
  | unit => exact ⟨fun _ ↦ 0,contDiff_const,fun _ ↦ hasFDerivAt_const _ _⟩
  | @step u hu d hd hv a ih =>
    obtain ⟨L,hL,hf'⟩ := ih
    obtain ⟨g,hg,he⟩ := hf.2 _ hv
    obtain ⟨A,hA,hz,he'⟩ := line_variation hd hg.continuous (Direction.full hd he)
    refine ⟨fun y ↦ L y + a.smulRight (g y),hL.add (contDiff_const.smulRight (hx g hg)),?_⟩
    intro y
    have hc : Continuous (fun z ↦ A (y*u z,a z)) :=
      hA.comp ((continuous_const.mul hu.continuous).prodMk a.continuous)
    have h' := (hf' y).add (first_linear hc.continuousAt a)
    simpa only [← mul_assoc,he',map_zero,hu.zero,mul_one,hz,Pi.add_def] using h'

end Extension
end Compact
end BMSZ.Analysis.OpenCell
