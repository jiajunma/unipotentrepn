import CombUnipotent.LeviExtension.InducedJOneStable
import CombUnipotent.LeviExtension.InducedJOneRight
import CombUnipotent.LeviExtension.InducedEvaluationModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory
open scoped Classical

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- Every normalized operator maps the evaluation subspace onto itself. -/
theorem normalizedOperator_values_image (S : Sections D X Y) (p : Q) : normalizedOperator S p '' (sectionValues S : Set X.V) = (sectionValues S : Set X.V) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact sectionValues_normalized S p y hy
  · intro hx
    exact ⟨normalizedOperator S p⁻¹ x,
      sectionValues_normalized S p⁻¹ x hx,
      normalizedOperator_on_values_right_inv S p x hx⟩

end BMSZ.Theory.LeviExtension
