import CombUnipotent.Analysis.OpenCellCompactCharacterZero

/-! # Analytic multiplicative characters of a central real matrix algebra -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
namespace Siegel
open ContinuousLinearMap
variable {U I : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
namespace Datum
variable (D : Datum I U)

theorem locally_constant {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : V → ℝ} {x : V} (he : ∀ᶠ A in 𝓝 x, DifferentiableAt ℝ F A)
    (h₀ : ∀ᶠ A in 𝓝 x, fderiv ℝ F A = 0) : ∀ᶠ A in 𝓝 x, F A = F x := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (he.and h₀)
  filter_upwards [Metric.ball_mem_nhds x hr] with A hA
  exact (convex_ball x r).is_const_of_fderivWithin_eq_zero
    (fun y hy ↦ (h hy).1.differentiableWithinAt)
    (fun y hy ↦ (fderivWithin_of_isOpen Metric.isOpen_ball hy).trans (h hy).2)
    hA (Metric.mem_ball_self hr)

theorem character_unique (hc : D.Central) (f g : D.levi → ℝ)
    (hf : AnalyticOnNhd ℝ f Set.univ) (hg : AnalyticOnNhd ℝ g Set.univ)
    (mf : ∀ A X, f (D.left A X) = f A * f X)
    (mg : ∀ A X, g (D.left A X) = g A * g X)
    (hs : ∀ t : ℝ, f (t • D.eye) = g (t • D.eye))
    (h1 : g D.eye = 1) : f = g := by
  let r (A) := f A / g A
  have mf' (A X) : r (D.left A X) = r A * r X := by
    unfold r
    rw [mf,mg,div_mul_div_comm]
  have h1' : f D.eye = 1 := by simpa [h1] using hs 1
  have h₀ : r D.eye = 1 := by unfold r; rw [h1',h1,div_one]
  have hd (A) (h : g A ≠ 0) : DifferentiableAt ℝ r A :=
    (hf A trivial).differentiableAt.mul ((hg A trivial).differentiableAt.inv h) |>.congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ div_eq_mul_inv _ _)
  have hn : ∀ᶠ A in 𝓝 D.eye, g A ≠ 0 :=
    (hg D.eye trivial).continuousAt.eventually_ne (by rw [h1]; exact one_ne_zero)
  have he : ∀ᶠ A in 𝓝 D.eye, r A ≠ 0 ∧ DifferentiableAt ℝ r A := by
    filter_upwards [hn,(hf D.eye trivial).continuousAt.eventually_ne
      (by rw [h1']; exact one_ne_zero : f D.eye ≠ 0)] with A ha hb
    exact ⟨div_ne_zero hb ha,hd A ha⟩
  have hsc : ∀ᶠ t : ℝ in 𝓝 1, r (t • D.eye) = 1 := by
    have hL : Tendsto (fun t : ℝ ↦ t • D.eye) (𝓝 1) (𝓝 D.eye) := by
      change Tendsto (toSpanSingleton ℝ D.eye) (𝓝 1) (𝓝 D.eye)
      simpa [toSpanSingleton_apply] using (toSpanSingleton ℝ D.eye).continuous.tendsto 1
    filter_upwards [hL.eventually hn] with t ht
    unfold r; rw [hs,div_self ht]
  have hz := D.deriv_zero mf' he.self_of_nhds.2 hc hsc he
  have heq := locally_constant (F := r) (he.mono fun _ h ↦ h.2) hz
  apply hf.eq_of_eventuallyEq hg (z₀ := D.eye)
  filter_upwards [hn,heq] with A h h'
  exact (div_eq_one_iff_eq h).mp (h'.trans h₀)

end Datum
end Siegel
end Compact
end BMSZ.Analysis.OpenCell
