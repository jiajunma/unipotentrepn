import CombUnipotent.Analysis.OpenCellCompactJets
import Mathlib.Analysis.LocallyConvex.Barrelled

/-! # Joint continuity and the compact chain rule -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped InnerProductSpace
open Closure
variable {K E : Type*} [Group K] [TopologicalSpace K] [CompactSpace K] [IsTopologicalGroup K]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [T2Space E] [CompleteSpace E] [FirstCountableTopology E]
  {σ : K →* (E →L[ℂ] E)}
  {P : Set (ℝ → K)}

omit [T2Space E] [IsTopologicalGroup K] in
theorem jointly (h : ∀ x, Continuous fun k ↦ σ k x) :
    Continuous (fun p : E × K ↦ σ p.2 p.1) := by
  have hb := frechet_baire E
  have he : Equicontinuous (fun k x ↦ σ k x) :=
    (PolynormableSpace.banach_steinhaus (𝓕 := fun k ↦ σ k)
      (fun x ↦ (isCompact_range (h x)).isVonNBounded ℂ)).equicontinuous
  apply continuous_iff_continuousAt.mpr
  intro p
  have hd : Tendsto (fun t : E × K ↦ σ t.2 p.1) (𝓝 p) (𝓝 (σ p.2 p.1)) :=
    ((h p.1).comp continuous_snd).continuousAt
  refine hd.congr_uniformity ?_
  rw [tendsto_def]
  intro U hU
  filter_upwards [continuous_fst.continuousAt.eventually (he p.1 U hU)] with q hq
  exact hq q.2

omit [IsTopologicalGroup K] [CompactSpace K] in
theorem axis_chain {p : ℝ → K} {T : E →L[ℂ] E} {a : ℝ → ℝ}
    (hp : Direction p) (hσ : Weak (σ ∘ p))
    (hd : ∀ x, Tendsto (delta (fun t ↦ σ (p t) x)) atTop (𝓝 (T x)))
    (ha : ContDiff ℝ 2 a) (hz : a 0 = 0) (x : E) :
    Tendsto (delta (fun t ↦ σ (p (a t)) x)) atTop (𝓝 ((↑(deriv a 0) : ℂ) • T x)) := by
  have hu : Weak (fun t ↦ σ (p (a t))) := fun x L ↦ (hσ x L).comp ha
  obtain ⟨A,hA⟩ := hu.derivative
  have h : A x = (↑(deriv a 0) : ℂ) • T x := by
    let : Module ℝ E := Module.compHom E (algebraMap ℝ ℂ)
    let : IsScalarTower ℝ ℂ E := IsScalarTower.restrictScalars ℝ ℂ E
    let : LocallyConvexSpace ℝ E :=
      (PolynormableSpace.withSeminorms ℂ E).toLocallyConvexSpace
    by_contra ne
    obtain ⟨L,hL⟩ := RCLike.geometric_hahn_banach_point_point (𝕜 := ℂ) ne
    apply hL.ne
    apply congrArg RCLike.re
    have h₀ := direction_derivative hp hσ hd x L (a 0)
    have h₁ := h₀.scomp (0 : ℝ) ((ha.differentiable (by simp) 0).hasDerivAt)
    have ht : Tendsto Closure.step atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨step_lim,Eventually.of_forall fun n ↦ (step_pos n).ne'⟩
    have h₂ := h₁.tendsto_slope_zero.comp ht
    simp only [hz,hp.zero,map_one,Complex.real_smul] at h₂
    rw [map_smul,smul_eq_mul]
    refine tendsto_nhds_unique ?_ h₂
    simpa only [Function.comp_def,delta,zero_add,map_smul,map_sub,smul_eq_mul,
      Complex.real_smul,Complex.ofReal_inv,hz,hp.zero,map_one]
      using (L.continuous.tendsto _).comp (hA x)
  rw [← h]
  exact hA x
end Compact
end BMSZ.Analysis.OpenCell
