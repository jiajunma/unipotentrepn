import CombUnipotent.LeviExtension.InducedModReal
import CombUnipotent.LeviExtension.InducedSectionJet

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory Filter
open scoped Classical Topology

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- The embedded positive square root tends to one. -/
theorem section_sqrt_modulus_tendsto (D : Decomposition Q dk) (p : ℝ → Q) (lam : ℂ) (hδ : sectionJet (fun t => (D.δ (p t) : ℂ)) 1 lam) : Tendsto (fun t => (Real.sqrt (D.δ (p t)) : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
  have hsqrt : Tendsto (fun t => Real.sqrt (D.δ (p t))) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto (1 : ℝ)).comp
      (section_modulus_tendsto D p lam hδ)
  simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp hsqrt

end BMSZ.Theory.LeviExtension
