import CombUnipotent.LeviExtension.InducedJTwoIdentity
import CombUnipotent.LeviExtension.InducedSectionJet

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory Filter
open scoped Classical Topology

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- The derivative of a factored section is the sum of the compact and parabolic terms. -/
theorem invertedValue_product_jet (S : Sections D X Y) (k : K) (y : Y.V) (p : ℝ → Q) (c : ℝ → K) (u b : X.V) (m : LeviLaw S) (h0 : p 0 = 1) (hu : sectionJet (fun t => invertedValue S (k * (c t)⁻¹) y) (invertedValue S k y) u) (hb : sectionJet (fun t => normalizedOperator S (p t) (invertedValue S k y)) (invertedValue S k y) b) (hc : ContinuousAt (fun z : ℝ × X.V => normalizedOperator S (p z.1) z.2) (0, u)) : sectionJet (fun t => normalizedOperator S (p t) (invertedValue S (k * (c t)⁻¹) y)) (invertedValue S k y) (u + b) := by
  refine sectionJet_operator_at_one (fun t => normalizedOperator S (p t))
    (fun t => invertedValue S (k * (c t)⁻¹) y) (invertedValue S k y) u b hu hb hc ?_
  rw [h0]
  exact normalizedOperator_one m u

end BMSZ.Theory.LeviExtension
