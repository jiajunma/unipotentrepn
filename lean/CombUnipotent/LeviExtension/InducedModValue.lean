import CombUnipotent.LeviExtension.InducedModParameter
import CombUnipotent.LeviExtension.InducedModIncrement
import CombUnipotent.LeviExtension.InducedSectionJet

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter
open scoped Classical Topology

variable {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]

/-- Convergence of a difference quotient forces convergence to its base value. -/
theorem sectionJet_tendsto (f : ℝ → V) (v : V) (u : V) (h : sectionJet f v u) : Tendsto f (𝓝[≠] (0 : ℝ)) (𝓝 v) := by
  change Tendsto (sectionSlope f v) (𝓝[≠] (0 : ℝ)) (𝓝 u) at h
  have hparam : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℂ)) := by
    simpa using (section_parameter_limit (0 : ℝ))
  have hzero : Tendsto (fun t : ℝ => (t : ℂ) • sectionSlope f v t)
      (𝓝[≠] (0 : ℝ)) (𝓝 (0 : V)) := by
    simpa using hparam.smul h
  have hadd : Tendsto (fun t : ℝ => (t : ℂ) • sectionSlope f v t + v)
      (𝓝[≠] (0 : ℝ)) (𝓝 v) := by
    simpa using hzero.add_const v
  refine Filter.Tendsto.congr' ?_ hadd
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ (0 : ℝ) := by simpa using ht
  rw [sectionSlope_increment f v t ht0, sub_add_cancel]

end BMSZ.Theory.LeviExtension
