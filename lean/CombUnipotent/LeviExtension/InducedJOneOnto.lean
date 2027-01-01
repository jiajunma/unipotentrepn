import CombUnipotent.LeviExtension.InducedJOneActOne
import CombUnipotent.LeviExtension.InducedJOneActMul
import CombUnipotent.LeviExtension.InducedEvaluationModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory
open scoped Classical

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- Surjective evaluation suffices for the global operator law. -/
theorem leviLaw_of_sectionAtOne_surjective (S : Sections D X Y) (h : Function.Surjective (sectionAtOne S)) : LeviLaw S := by
  constructor
  · intro x
    obtain ⟨y, hy⟩ := h x
    apply levi_on_values_one S x
    exact ⟨y, hy⟩
  · intro p q x
    obtain ⟨y, hy⟩ := h x
    apply levi_on_values_mul S p q x
    exact ⟨y, hy⟩

end BMSZ.Theory.LeviExtension
