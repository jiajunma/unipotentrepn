import Mathlib.Topology.CompactOpen
import CombUnipotent.LeviExtension.CompactModelOverlap
import CombUnipotent.Theory.InducedUnitaryHaar
import CombUnipotent.LeviExtension.InducedSectionJet
import CombUnipotent.LeviExtension.InducedEvalLift
import CombUnipotent.LeviExtension.InducedVelocityValue
import CombUnipotent.LeviExtension.InducedJOneOne
import CombUnipotent.LeviExtension.InducedEvaluationModel

local notation "Function.comp_apply" => Function.comp_def

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter MeasureTheory InducedUnitary SmoothInduction
open scoped Classical Topology
variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- Evaluate a convergent family of sections along a parabolic path at the identity. -/
theorem levi_velocity_joint [T2Space G] [LocallyCompactSpace G] (S : Sections D X Y) (p : ℝ → Q) (h0 : p 0 = 1) (hp : ContinuousAt p 0) (s : ℝ → Y.V) (d : Y.V) (hd : Tendsto s (𝓝[≠] (0 : ℝ)) (𝓝 d)) :
    Tendsto (fun t => S.realize (s t) (p t).val) (𝓝[≠] (0 : ℝ)) (𝓝 (sectionAtOne S d)) := by
  have hp' : Tendsto p (𝓝[≠] (0 : ℝ)) (𝓝 (p 0)) :=
    hp.tendsto.mono_left nhdsWithin_le_nhds
  rw [h0] at hp'
  have hpair : Tendsto (fun t => (p t, s t)) (𝓝[≠] (0 : ℝ))
      (𝓝 ((1 : Q), d)) := hp'.prodMk_nhds hd
  have hcont := (levi_evaluation_lift S).tendsto ((1 : Q), d)
  have hcomp := hcont.comp hpair
  rw [sectionAtOne_apply]
  simpa only [Function.comp_apply, levi_velocity_value, Subgroup.coe_one] using hcomp

end BMSZ.Theory.LeviExtension
