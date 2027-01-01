import CombUnipotent.LeviExtension.InducedJTwoProduct
import CombUnipotent.LeviExtension.InducedSectionJet

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter
open scoped Classical Topology

variable {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]

/-- If the initial operator fixes the derivative the two contributions add. -/
theorem sectionJet_operator_at_one [IsTopologicalAddGroup V] (A : ℝ → V →ₗ[ℂ] V) (f : ℝ → V) (v u : V) (b : V) (hf : sectionJet f v u) (ha : sectionJet (fun t => A t v) v b) (hc : ContinuousAt (fun z : ℝ × V => A z.1 z.2) (0, u)) (h0 : A 0 u = u) :
    sectionJet (fun t => A t (f t)) v (u + b) := by
  simpa only [h0] using sectionJet_operator A f v u b hf ha hc

end BMSZ.Theory.LeviExtension
