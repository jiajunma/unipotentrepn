import CombUnipotent.LeviExtension.InducedSectionJet

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter
open scoped Classical Topology

variable {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]

/-- The parameter and the difference quotient converge jointly. -/
theorem sectionSlope_pair (f : ℝ → V) (v u : V) (h : sectionJet f v u) : Tendsto (fun t => (t, sectionSlope f v t)) (𝓝[≠] (0 : ℝ)) (𝓝 (0, u)) := by
  exact Tendsto.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds) h

end BMSZ.Theory.LeviExtension
