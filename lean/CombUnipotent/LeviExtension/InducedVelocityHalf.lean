import Mathlib.Topology.CompactOpen
import CombUnipotent.LeviExtension.CompactModelOverlap
import CombUnipotent.Theory.InducedUnitaryHaar
import CombUnipotent.LeviExtension.InducedSectionJet
import CombUnipotent.LeviExtension.InducedVelocityFormula
import CombUnipotent.LeviExtension.InducedModOperator
import CombUnipotent.LeviExtension.InducedEvaluationModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter MeasureTheory InducedUnitary SmoothInduction
open scoped Classical Topology
variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- The normalized half modulus formula at a lifted velocity uses no global Levi law. -/
theorem levi_velocity_half [T2Space G] [LocallyCompactSpace G] (S : Sections D X Y) (k : K) (y : Y.V) (g : ℝ → G) (p : ℝ → Q) (c : ℝ → K) (he : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (k : G)⁻¹ * g t = (p t : G) * (c t : G) * (k : G)⁻¹) (z : Y.V) (hy : sectionJet (fun t => Y.act (g t) y) y z) (d : Y.V) (h0 : p 0 = 1) (hp : ContinuousAt p 0) (hd : sectionJet (fun t => Y.act ((c t : G) * (k : G)⁻¹) y) (Y.act (k : G)⁻¹ y) d) (lam : ℂ) (hδ : sectionJet (fun t => (D.δ (p t) : ℂ)) 1 lam) (w₁ : X.V) (hw : sectionJet (fun t => X.act (S.levi (p t)) (invertedValue S k y)) (invertedValue S k y) w₁) : invertedValue S k z = sectionAtOne S d + (w₁ + (lam / 2) • (invertedValue S k y)) := by
  exact levi_velocity_formula S k y g p c he z hy d h0 hp hd _
    (normalizedOperator_jet S p lam hδ (invertedValue S k y) w₁ hw)

end BMSZ.Theory.LeviExtension
