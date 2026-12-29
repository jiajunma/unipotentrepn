import CombUnipotent.Theory.JAMSAnnihilator

/-! # The unitarity target in terms of containment of the invariant ideal -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS
open BMSZ.Theory.Paper.JAMS.Family
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Analysis BMSZ.Analysis.RootDensity
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Analysis.Symplectic.Two BMSZ.Theory BMSZ.Theory.InducedUnitary
open BMSZ.Orbit
open DualPart BMSZ.Counting.ComplexGroups

theorem theorem21_ideal_iff :
    BMSZ.Theory.Paper.Theorem21 ↔ ∀ (xs : DualPart) {G : Type} [Group G] (X : Action G),
      PaperSpecial xs X → BMSZ.Theory.UnitaryLift.Unitarizable X := by
  constructor
  · intro h xs G i X hp
    exact h xs X ((annihilator_iff xs X).mpr hp)
  · intro h xs G i X hp
    exact h xs X ((annihilator_iff xs X).mp hp)

end BMSZ.Theory.Paper.JAMS
