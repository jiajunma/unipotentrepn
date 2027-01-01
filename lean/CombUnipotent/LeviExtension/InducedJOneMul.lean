import CombUnipotent.LeviExtension.InducedJOneOne
import CombUnipotent.LeviExtension.InducedJOneApply
import CombUnipotent.LeviExtension.InducedEvaluationModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory
open scoped Classical

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- Multiplication on section values requires no law for the selector. -/
theorem normalizedOperator_on_values_mul (S : Sections D X Y) (p q : Q) (x : X.V) (hx : x ∈ sectionValues S) : normalizedOperator S (p*q) x = normalizedOperator S p (normalizedOperator S q x) := by
  change x ∈ LinearMap.range (sectionAtOne S) at hx
  obtain ⟨y, rfl⟩ := hx
  simp only [sectionAtOne_apply]
  rw [normalizedOperator_section S (p * q) y 1,
      normalizedOperator_section S q y 1,
      normalizedOperator_section S p y ((q : G) * 1)]
  simp only [Subgroup.coe_mul, mul_one]

end BMSZ.Theory.LeviExtension
