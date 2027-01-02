import Mathlib.Topology.CompactOpen
import CombUnipotent.LeviExtension.CompactModelOverlap
import CombUnipotent.Theory.InducedUnitaryHaar
import CombUnipotent.LeviExtension.InducedSectionJet
import CombUnipotent.LeviExtension.InducedJOneTranslate
import CombUnipotent.LeviExtension.InducedJTwoRead
import CombUnipotent.LeviExtension.InducedEvaluationModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter MeasureTheory InducedUnitary SmoothInduction
open scoped Classical Topology
variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- Evaluation of the compact translate in the given order recovers the inverted section. -/
theorem levi_velocity_read (S : Sections D X Y) (k : K) (y : Y.V) (a : K) : sectionAtOne S (Y.act ((a : G) * (k : G)⁻¹) y) = invertedValue S (k * a⁻¹) y := by
  rw [sectionAtOne_translate, invertedValue_apply, Subgroup.coe_mul, Subgroup.coe_inv,
    mul_inv_rev, inv_inv]

end BMSZ.Theory.LeviExtension
