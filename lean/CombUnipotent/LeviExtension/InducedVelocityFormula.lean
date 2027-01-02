import Mathlib.Topology.CompactOpen
import CombUnipotent.LeviExtension.CompactModelOverlap
import CombUnipotent.Theory.InducedUnitaryHaar
import CombUnipotent.LeviExtension.InducedSectionJet
import CombUnipotent.LeviExtension.InducedVelocityProduct
import CombUnipotent.LeviExtension.InducedVelocityRead
import CombUnipotent.LeviExtension.InducedJOneTranslate
import CombUnipotent.LeviExtension.InducedJTwoRead
import CombUnipotent.LeviExtension.InducedJTwoCongr
import CombUnipotent.LeviExtension.InducedJTwoUnique
import CombUnipotent.LeviExtension.InducedJTwoOrbit
import CombUnipotent.LeviExtension.InducedJTwoLocal
import CombUnipotent.LeviExtension.InducedEvaluationModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter MeasureTheory InducedUnitary SmoothInduction
open scoped Classical Topology
variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- A lifted compact derivative yields the pointwise formula with only the fixed vector normalized jet. -/
theorem levi_velocity_formula [T2Space G] [LocallyCompactSpace G] (S : Sections D X Y) (k : K) (y : Y.V) (g : ℝ → G) (p : ℝ → Q) (c : ℝ → K) (he : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (k : G)⁻¹ * g t = (p t : G) * (c t : G) * (k : G)⁻¹) (z : Y.V) (hy : sectionJet (fun t => Y.act (g t) y) y z) (d : Y.V) (h0 : p 0 = 1) (hp : ContinuousAt p 0) (hd : sectionJet (fun t => Y.act ((c t : G) * (k : G)⁻¹) y) (Y.act (k : G)⁻¹ y) d) (b : X.V) (hb : sectionJet (fun t => normalizedOperator S (p t) (invertedValue S k y)) (invertedValue S k y) b) : invertedValue S k z = sectionAtOne S d + b := by
  have hv : sectionAtOne S (Y.act (k : G)⁻¹ y) = invertedValue S k y := by
    rw [sectionAtOne_translate, invertedValue_apply]
  rw [← hv] at hb
  have hprod := levi_velocity_product S p h0 hp
    (fun t => Y.act ((c t : G) * (k : G)⁻¹) y)
    (Y.act (k : G)⁻¹ y) d hd b hb
  rw [hv] at hprod
  simp only [levi_velocity_read] at hprod
  have horbit := invertedValue_orbit_jet S k y g z hy
  have hother :
      sectionJet
        (fun t => normalizedOperator S (p t) (invertedValue S (k * (c t)⁻¹) y))
        (invertedValue S k y) (invertedValue S k z) :=
    sectionJet_congr
      (fun t => invertedValue S k (Y.act (g t) y))
      (invertedValue S k y) (invertedValue S k z) horbit
      (fun t => normalizedOperator S (p t) (invertedValue S (k * (c t)⁻¹) y))
      (invertedValue_factor_eventually S k y g p c he)
  exact (sectionJet_unique _ _ _ _ hprod hother).symm

end BMSZ.Theory.LeviExtension
