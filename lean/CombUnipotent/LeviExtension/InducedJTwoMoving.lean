import CombUnipotent.LeviExtension.InducedJTwoPair
import CombUnipotent.LeviExtension.InducedSectionJet

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter
open scoped Classical Topology

variable {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]

/-- An applied operator continuous at the limit preserves convergence. -/
theorem sectionSlope_moving (A : ℝ → V →ₗ[ℂ] V) (f : ℝ → V) (v u : V) (h : sectionJet f v u)
    (hc : ContinuousAt (fun z : ℝ × V => A z.1 z.2) (0, u)) :
    Tendsto (fun t => A t (sectionSlope f v t)) (𝓝[≠] (0 : ℝ)) (𝓝 (A 0 u)) := by
  exact hc.tendsto.comp (sectionSlope_pair f v u h)

end BMSZ.Theory.LeviExtension
