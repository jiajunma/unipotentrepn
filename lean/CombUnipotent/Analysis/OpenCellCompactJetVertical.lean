import CombUnipotent.Analysis.OpenCellCompactJetMatched

/-! # Vertical derivatives on scalar and vector fibres -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open Closure
namespace Derivative
variable {H E U : Type*} [Group H]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [AddCommGroup U] [Module ℂ U] [UniformSpace U] [IsUniformAddGroup U]
  [PolynormableSpace ℂ U] [T2Space U]
  {σ : H →* (E →L[ℂ] E)} {p : ℝ → H} {A : E →L[ℂ] E} {ev : E →L[ℂ] U}

theorem Diff.vertical [FirstCountableTopology U] [CompleteSpace U]
    {T : ℝ → U →L[ℂ] U} (h : Diff σ p A) (hw : Weak T)
    (he : ∀ t x, ev (σ (p t) x) = T t (ev x)) : Vertical ev A := by
  obtain ⟨B,hB⟩ := hw.derivative
  refine ⟨B,fun x ↦ ?_⟩
  apply tendsto_nhds_unique ((ev.continuous.tendsto _).comp (h x))
  refine (hB (ev x)).congr (fun i ↦ ?_)
  simp only [delta,Function.comp_apply,map_smul,map_sub,he]

theorem Diff.character {c : ℝ → ℂ} (h : Diff σ p A)
    (he : ∀ t x, ev (σ (p t) x) = c t • ev x) : Vertical ev A := by
  by_cases h₀ : ∀ x, ev x = 0
  · exact ⟨0,fun x ↦ by rw [h₀]; rfl⟩
  push Not at h₀
  obtain ⟨x,hx⟩ := h₀
  let : Module ℝ U := Module.compHom U (algebraMap ℝ ℂ)
  let : IsScalarTower ℝ ℂ U := IsScalarTower.restrictScalars ℝ ℂ U
  let : LocallyConvexSpace ℝ U :=
    (PolynormableSpace.withSeminorms ℂ U).toLocallyConvexSpace
  obtain ⟨L,hL⟩ := RCLike.geometric_hahn_banach_point_point (𝕜 := ℂ) hx
  have hne : L (ev x) ≠ 0 := by
    intro e
    apply hL.ne
    rw [map_zero,e]
  have hh (y) : Tendsto (fun i ↦ delta c i • ev y) atTop (𝓝 (ev (A y))) := by
    refine ((ev.continuous.tendsto _).comp (h y)).congr (fun i ↦ ?_)
    simp only [delta,Function.comp_apply,map_smul,map_sub,he,smul_eq_mul,← smul_smul,sub_smul]
  let a := L (ev (A x)) / L (ev x)
  have hc : Tendsto (delta c) atTop (𝓝 a) := by
    refine (((L.continuous.tendsto _).comp (hh x)).div_const _).congr (fun i ↦ ?_)
    simp only [Function.comp_apply,map_smul,smul_eq_mul,mul_div_cancel_right₀ _ hne]
  exact ⟨a • ContinuousLinearMap.id ℂ U,fun y ↦
    tendsto_nhds_unique (hh y) (hc.smul_const (ev y))⟩


end Derivative

end Compact
end BMSZ.Analysis.OpenCell
