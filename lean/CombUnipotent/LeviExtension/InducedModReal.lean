import CombUnipotent.LeviExtension.InducedModValue
import CombUnipotent.LeviExtension.InducedSectionJet

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory Filter
open scoped Classical Topology

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- The real modulus tends to one when its embedded derivative exists. -/
theorem section_modulus_tendsto (D : Decomposition Q dk) (p : ℝ → Q) (lam : ℂ) (hδ : sectionJet (fun t => (D.δ (p t) : ℂ)) 1 lam) : Tendsto (fun t => D.δ (p t)) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
  have h := (Complex.continuous_re.tendsto 1).comp
    (sectionJet_tendsto (fun t => (D.δ (p t) : ℂ)) 1 lam hδ)
  simpa [Function.comp_def] using h

end BMSZ.Theory.LeviExtension
