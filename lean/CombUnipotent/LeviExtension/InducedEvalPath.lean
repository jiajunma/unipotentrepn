import Mathlib.Topology.CompactOpen
import CombUnipotent.LeviExtension.CompactModelOverlap
import CombUnipotent.Theory.InducedUnitaryHaar
import CombUnipotent.LeviExtension.InducedEvalJoint
import CombUnipotent.LeviExtension.InducedEvaluationModel

attribute [local irreducible] BMSZ.Theory.LeviExtension.normalizedOperator

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter MeasureTheory InducedUnitary SmoothInduction
open scoped Classical Topology
variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- A parabolic path continuous at zero transports the joint continuity to every velocity. -/
theorem levi_evaluation_path [T2Space G] [LocallyCompactSpace G] [LocallyCompactSpace Q]
    (S : Sections D X Y) (hE : Topology.IsQuotientMap (sectionAtOne S)) (p : ℝ → Q)
    (hp : ContinuousAt p 0) (u : X.V) :
    ContinuousAt (fun z : ℝ × X.V => normalizedOperator S (p z.1) z.2) (0, u) := by
  have h₁ : ContinuousAt (fun z : ℝ × X.V => p z.1) (0, u) :=
    hp.comp_of_eq continuous_fst.continuousAt rfl
  have h : ContinuousAt (fun z : ℝ × X.V => (p z.1, z.2)) (0, u) :=
    h₁.prodMk continuous_snd.continuousAt
  have hj : ContinuousAt (fun w : Q × X.V => normalizedOperator S w.1 w.2) (p 0, u) :=
    (levi_evaluation_joint S hE).continuousAt
  exact hj.comp_of_eq h rfl

end BMSZ.Theory.LeviExtension
