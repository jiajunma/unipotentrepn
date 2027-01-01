import CombUnipotent.LeviExtension.InducedJTwoOrbit
import CombUnipotent.LeviExtension.InducedJTwoLocal
import CombUnipotent.LeviExtension.InducedJTwoApply
import CombUnipotent.LeviExtension.InducedJTwoCongr
import CombUnipotent.LeviExtension.InducedJTwoUnique
import CombUnipotent.LeviExtension.InducedSectionJet

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory Filter
open scoped Classical Topology

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- Differentiation of the actual normalized section under a local factorization. -/
theorem invertedValue_derivative (S : Sections D X Y) (k : K) (y : Y.V) (g : ℝ → G) (p : ℝ → Q) (c : ℝ → K) (he : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (k : G)⁻¹ * g t = (p t : G) * (c t : G) * (k : G)⁻¹) (z : Y.V) (hy : sectionJet (fun t => Y.act (g t) y) y z) (u b : X.V) (m : LeviLaw S) (h0 : p 0 = 1) (hu : sectionJet (fun t => invertedValue S (k * (c t)⁻¹) y) (invertedValue S k y) u) (hb : sectionJet (fun t => normalizedOperator S (p t) (invertedValue S k y)) (invertedValue S k y) b) (hc : ContinuousAt (fun z : ℝ × X.V => normalizedOperator S (p z.1) z.2) (0, u)) : invertedValue S k z = u + b := by
  have horb := invertedValue_orbit_jet S k y g z hy
  have heq := invertedValue_factor_eventually S k y g p c he
  have hprod := invertedValue_product_jet S k y p c u b m h0 hu hb hc
  have hleft := sectionJet_congr _ _ _ horb _ heq
  exact sectionJet_unique _ _ _ _ hleft hprod

end BMSZ.Theory.LeviExtension
