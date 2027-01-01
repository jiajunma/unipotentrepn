import CombUnipotent.LeviExtension.InducedJTwoMap
import CombUnipotent.LeviExtension.InducedSectionJet

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory Filter
open scoped Classical Topology

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- Orbit differentiation commutes with inverted evaluation. -/
theorem invertedValue_orbit_jet (S : Sections D X Y) (k : K) (y : Y.V) (g : ℝ → G) (z : Y.V) (hy : sectionJet (fun t => Y.act (g t) y) y z) : sectionJet (fun t => invertedValue S k (Y.act (g t) y)) (invertedValue S k y) (invertedValue S k z) := by
  exact sectionJet_map (invertedValue S k) (fun t => Y.act (g t) y) y z hy

end BMSZ.Theory.LeviExtension
