import CombUnipotent.Theory.GoodIntegralSamples
import CombUnipotent.Analysis.OpenCellFrechetContinuous

/-! # The fundamental theorem along a Fréchet curve from a separating family -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

namespace Directional

open Frechet

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [CompleteSpace E]

theorem interval (g : ℝ → E) (hg : Continuous g) (a b : ℝ) :
    ∃ y : E, ∀ L : E →L[ℂ] ℂ, L y = ∫ t in a..b, L (g t) := by
  let : (uniformity E).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let : PseudoMetricSpace E := UniformSpace.pseudoMetricSpace E
  have h (a b : ℝ) : SummableIn (volume.restrict (Set.Ioc a b)) g :=
    ⟨hg.stronglyMeasurable,fun _ hp ↦
      ((hp.comp hg).integrableOn_Icc (μ := volume)).mono_set Set.Ioc_subset_Icc_self⟩
  refine ⟨(h a b).integral - (h b a).integral,fun L ↦ ?_⟩
  rw [map_sub,((h a b).represents L).2,((h b a).represents L).2]
  rfl

variable {I : Type*} (e : I → E →L[ℂ] ℂ)

theorem curve (hi : ∀ x y, (∀ i, e i x = e i y) → x = y)
    {f g : ℝ → E} (hg : Continuous g)
    (h : ∀ i t, HasDerivAt (fun s ↦ e i (f s)) (e i (g t)) t)
    (L : E →L[ℂ] ℂ) (t : ℝ) :
    HasDerivAt (fun s ↦ L (f s)) (L (g t)) t := by
  have hc : Continuous (fun s ↦ L (g s)) := L.continuous.comp hg
  have he : (fun s ↦ L (f s)) = fun s ↦ (∫ r in (0:ℝ)..s, L (g r)) + L (f 0) := by
    funext b
    obtain ⟨y,hy⟩ := interval g hg 0 b
    have hf : f b - f 0 = y := by
      apply hi
      intro i
      rw [map_sub,hy]
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ h i x)
        (((e i).continuous.comp hg).intervalIntegrable 0 b)).symm
    rw [← hy,← hf,map_sub,sub_add_cancel]
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).add_const _

end Directional

end BMSZ.Theory.GoodIntegral
