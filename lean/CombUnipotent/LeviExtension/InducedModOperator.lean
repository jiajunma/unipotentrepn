import CombUnipotent.LeviExtension.InducedModWeight
import CombUnipotent.LeviExtension.InducedModHalf
import CombUnipotent.LeviExtension.InducedSectionJet

noncomputable section

namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory Filter
open scoped Classical Topology

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}

/-- Normalized operator differentiation on a given vector. -/
theorem normalizedOperator_jet (S : Sections D X Y) (p : ℝ → Q) (lam : ℂ) (hδ : sectionJet (fun t => (D.δ (p t) : ℂ)) 1 lam) (v z : X.V) (hz : sectionJet (fun t => X.act (S.levi (p t)) v) v z) : sectionJet (fun t => normalizedOperator S (p t) v) v (z + (lam / 2) • v) := by
  change sectionJet (fun t => (Real.sqrt (D.δ (p t)) : ℂ) • X.act (S.levi (p t)) v) v
    (z + (lam / 2) • v)
  exact sectionJet_weighted (fun t => (Real.sqrt (D.δ (p t)) : ℂ)) (lam / 2)
    (section_sqrt_modulus_jet D p lam hδ)
    (fun t => X.act (S.levi (p t)) v) v z hz

end BMSZ.Theory.LeviExtension
