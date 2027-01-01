import CombUnipotent.LeviExtension.InducedSectionJet

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter
open scoped Classical Topology

variable {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]

/-- The real parameter embedded in the complex numbers tends to the embedded base point. -/
theorem section_parameter_limit (a : ℝ) : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] a) (𝓝 (a : ℂ)) := by
  exact (Complex.continuous_ofReal.tendsto a).mono_left nhdsWithin_le_nhds

end BMSZ.Theory.LeviExtension
