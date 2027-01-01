import CombUnipotent.LeviExtension.InducedJTwoFormula
import CombUnipotent.LeviExtension.InducedSectionJet

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory Filter
open scoped Classical Topology

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- A negative compact derivative contributes with its actual sign. -/
theorem invertedValue_derivative_sign (S : Sections D X Y) (k : K) (y : Y.V) (g : ℝ → G) (p : ℝ → Q) (c : ℝ → K) (he : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (k : G)⁻¹ * g t = (p t : G) * (c t : G) * (k : G)⁻¹) (z : Y.V) (hy : sectionJet (fun t => Y.act (g t) y) y z) (u b : X.V) (m : LeviLaw S) (h0 : p 0 = 1) (hu : sectionJet (fun t => invertedValue S (k * (c t)⁻¹) y) (invertedValue S k y) u) (hb : sectionJet (fun t => normalizedOperator S (p t) (invertedValue S k y)) (invertedValue S k y) b) (hc : ContinuousAt (fun z : ℝ × X.V => normalizedOperator S (p z.1) z.2) (0, u)) (d : X.V) (hd : u = -d) : invertedValue S k z = -d + b := by
  rw [invertedValue_derivative S k y g p c he z hy u b m h0 hu hb hc, hd]

end BMSZ.Theory.LeviExtension
