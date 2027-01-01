import CombUnipotent.LeviExtension.InducedJOneIntertwine
import CombUnipotent.LeviExtension.InducedEvaluationModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory
open scoped Classical

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- The evaluation subspace is preserved by all normalized operators. -/
theorem sectionValues_normalized (S : Sections D X Y) (p : Q) (x : X.V) (hx : x ∈ sectionValues S) : normalizedOperator S p x ∈ sectionValues S := by
  obtain ⟨y, hy⟩ := hx
  refine ⟨Y.act (p : G) y, ?_⟩
  rw [← hy]
  exact (sectionAtOne_intertwine S p y).symm

end BMSZ.Theory.LeviExtension
