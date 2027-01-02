import Mathlib.Topology.CompactOpen
import CombUnipotent.LeviExtension.CompactModelOverlap
import CombUnipotent.Theory.InducedUnitaryHaar
import CombUnipotent.LeviExtension.InducedJOneIntertwine
import CombUnipotent.LeviExtension.InducedJOneTranslate
import CombUnipotent.LeviExtension.InducedEvaluationModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter MeasureTheory InducedUnitary SmoothInduction
open scoped Classical Topology
variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- The pullback of the normalized action along section evaluation is continuous. -/
theorem levi_evaluation_lift [T2Space G] [LocallyCompactSpace G] (S : Sections D X Y) :
    Continuous (fun z : Q × Y.V => normalizedOperator S z.1 (sectionAtOne S z.2)) := by
  have h :
      (fun z : Q × Y.V => normalizedOperator S z.1 (sectionAtOne S z.2)) =
        (fun z : Q × Y.V => S.realize z.2 (z.1 : G)) := by
    funext z
    rw [sectionAtOne_intertwine S z.1 z.2,
      sectionAtOne_translate S z.2 (z.1 : G)]
  rw [h]
  exact continuous_eval.comp
    ((S.realize.continuous.comp continuous_snd).prodMk
      (continuous_subtype_val.comp continuous_fst))

end BMSZ.Theory.LeviExtension
