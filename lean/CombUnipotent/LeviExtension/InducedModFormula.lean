import CombUnipotent.LeviExtension.InducedModOperator
import CombUnipotent.LeviExtension.InducedJTwoFormula
import CombUnipotent.LeviExtension.InducedSectionJet

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory Filter
open scoped Classical Topology

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- The compact and Levi contributions plus the positive half-modulus term. -/
theorem invertedValue_half_modulus (S : Sections D X Y) (k : K) (y : Y.V) (g : ℝ → G) (p : ℝ → Q) (c : ℝ → K) (he : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (k : G)⁻¹ * g t = (p t : G) * (c t : G) * (k : G)⁻¹) (z : Y.V) (hy : sectionJet (fun t => Y.act (g t) y) y z) (u w : X.V) (m : LeviLaw S) (h0 : p 0 = 1) (hu : sectionJet (fun t => invertedValue S (k * (c t)⁻¹) y) (invertedValue S k y) u) (lam : ℂ) (hδ : sectionJet (fun t => (D.δ (p t) : ℂ)) 1 lam) (hw : sectionJet (fun t => X.act (S.levi (p t)) (invertedValue S k y)) (invertedValue S k y) w) (hc : ContinuousAt (fun z : ℝ × X.V => normalizedOperator S (p z.1) z.2) (0, u)) : invertedValue S k z = u + (w + (lam / 2) • invertedValue S k y) := by
  have hb := normalizedOperator_jet S p lam hδ (invertedValue S k y) w hw
  exact invertedValue_derivative S k y g p c he z hy u (w + (lam / 2) • invertedValue S k y) m h0 hu hb hc

end BMSZ.Theory.LeviExtension
