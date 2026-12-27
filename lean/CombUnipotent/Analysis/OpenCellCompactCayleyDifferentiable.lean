import CombUnipotent.Analysis.OpenCellCompactCayleyTransverse

/-! # Continuous scalar characters and local roots -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
namespace Cayley

theorem smooth_add (β : ℝ → ℂ) (hc : Continuous β) (h₀ : β 0 = 1)
    (h : ∀ x y, β (x+y) = β x * β y) : Differentiable ℝ β := by
  let F := fun x ↦ ∫ t in (0:ℝ)..x, β t
  have hd (x) : HasDerivAt F (β x) x :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  obtain ⟨r,hr⟩ : ∃ r, F r ≠ 0 := by
    by_contra! hF
    have he : F = fun _ ↦ 0 := funext hF
    have h₁ := hd 0
    rw [h₀,he] at h₁
    exact one_ne_zero (h₁.unique (hasDerivAt_const 0 0))
  have he : β = fun x ↦ (F (x+r) - F x) / F r := by
    funext x
    rw [eq_div_iff hr]
    unfold F
    rw [← intervalIntegral.integral_const_mul]
    simp_rw [← h]
    rw [intervalIntegral.integral_comp_add_left,add_zero,← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 x) (hc.intervalIntegrable x (x+r)),add_sub_cancel_left]
  rw [he]
  have hg : Differentiable ℝ F := fun x ↦ (hd x).differentiableAt
  exact ((hg.comp (differentiable_id.add_const _)).sub hg).div_const _

theorem smooth_root {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
    {f : N → ℂ} (h : f 0 = 1) (hc : ContinuousAt f 0) {n : ℕ} (hn : 0 < n)
    (hd : DifferentiableAt ℝ (fun x ↦ f x ^ n) 0) : DifferentiableAt ℝ f 0 := by
  let g := fun x : ℂ ↦ x ^ n
  have hg : HasStrictDerivAt g (n:ℂ) 1 := by
    simpa [g] using hasStrictDerivAt_pow n (1:ℂ)
  have hi : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hr := (hg.to_localInverse hi).hasDerivAt.differentiableAt.restrictScalars ℝ
  rw [show g 1 = f 0 ^ n by rw [h]] at hr
  have hh := hr.comp 0 hd
  have ht : Tendsto f (𝓝 0) (𝓝 1) := h ▸ hc.tendsto
  exact hh.congr_of_eventuallyEq ((ht.eventually (hg.eventually_left_inverse hi)).mono
    (fun _ he ↦ he.symm))
end Cayley
end Compact
end BMSZ.Analysis.OpenCell
