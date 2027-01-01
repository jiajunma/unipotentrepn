import CombUnipotent.LeviExtension.InducedEvaluationModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory
open scoped Classical

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- The normalized operator reads the section at the translated argument. -/
theorem normalizedOperator_section (S : Sections D X Y) (p : Q) (y : Y.V) (g : G) :
    normalizedOperator S p (S.realize y g) = S.realize y ((p : G) * g) := by
  exact (S.covariance p g y).symm

end BMSZ.Theory.LeviExtension
