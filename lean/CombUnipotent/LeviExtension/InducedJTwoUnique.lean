import CombUnipotent.LeviExtension.InducedSectionJet

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter
open scoped Classical Topology

variable {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]

/-- A section limit is unique in a Hausdorff module. -/
theorem sectionJet_unique [T2Space V] (f : ℝ → V) (v u : V) (w : V) (h : sectionJet f v u) (hw : sectionJet f v w) : u = w := by
  unfold sectionJet at h hw
  exact tendsto_nhds_unique h hw

end BMSZ.Theory.LeviExtension
