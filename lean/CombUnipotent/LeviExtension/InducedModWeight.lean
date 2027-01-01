import CombUnipotent.LeviExtension.InducedModSplit
import CombUnipotent.LeviExtension.InducedModValue
import CombUnipotent.LeviExtension.InducedSectionJet

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter
open scoped Classical Topology

variable {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]

/-- Derivative of a scalar weight equal to one at the base. -/
theorem sectionJet_weighted (b : ℝ → ℂ) (β : ℂ) (hb : sectionJet b 1 β) (f : ℝ → V) (v : V) (u : V) (hf : sectionJet f v u) : sectionJet (fun r => b r • f r) v (u + β • v) := by
  have hb_val : Tendsto b (𝓝[≠] (0 : ℝ)) (𝓝 (1 : ℂ)) :=
    sectionJet_tendsto b 1 β hb
  have hf_slope : Tendsto (sectionSlope f v) (𝓝[≠] (0 : ℝ)) (𝓝 u) := hf
  have hb_slope : Tendsto (sectionSlope b 1) (𝓝[≠] (0 : ℝ)) (𝓝 β) := hb
  have h1 : Tendsto (fun t => b t • sectionSlope f v t) (𝓝[≠] (0 : ℝ)) (𝓝 u) := by
    simpa only [one_smul] using hb_val.smul hf_slope
  have hv : Tendsto (fun _ : ℝ => v) (𝓝[≠] (0 : ℝ)) (𝓝 v) := tendsto_const_nhds
  have h2 : Tendsto (fun t => sectionSlope b 1 t • v) (𝓝[≠] (0 : ℝ)) (𝓝 (β • v)) :=
    hb_slope.smul hv
  have hsplit : sectionSlope (fun r => b r • f r) v =
      fun t => b t • sectionSlope f v t + sectionSlope b 1 t • v :=
    funext fun t => sectionSlope_weighted b f v t
  change Tendsto (sectionSlope (fun r => b r • f r) v) (𝓝[≠] (0 : ℝ)) (𝓝 (u + β • v))
  rw [hsplit]
  exact h1.add h2

end BMSZ.Theory.LeviExtension
