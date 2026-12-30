import CombUnipotent.Theory.JAMSPaperCoordinates

/-! # Identify paper membership with the full ideal test in all ten rows -/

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

theorem annihilator_iff {G : Type} [Group G] (xs : DualPart) (X : Action G) :
    Special xs X ↔ PaperSpecial xs X := by
  constructor
  · intro h
    cases h with
    | @real n Y h =>
      exact PaperSpecial.real ((typeA_ideal_iff realMatrix xs Y (real_differential_exists (X := Y))).mp h)
    | @quaternion n Y h =>
      exact PaperSpecial.quaternion ((typeA_ideal_iff quaternionMatrix xs Y (quaternion_differential_exists (X := Y))).mp h)
    | @unitary cv z Y h =>
      exact PaperSpecial.unitary ((unitary_ideal_iff cv z xs Y).mp h)
    | @classical s Y h =>
      exact PaperSpecial.classical ((classical_ideal_iff s xs Y).mp h)
  · intro h
    cases h with
    | @real n Y h =>
      exact Special.real ((typeA_ideal_iff realMatrix xs Y (real_differential_exists (X := Y))).mpr h)
    | @quaternion n Y h =>
      exact Special.quaternion ((typeA_ideal_iff quaternionMatrix xs Y (quaternion_differential_exists (X := Y))).mpr h)
    | @unitary cv z Y h =>
      exact Special.unitary ((unitary_ideal_iff cv z xs Y).mpr h)
    | @classical s Y h =>
      exact Special.classical ((classical_ideal_iff s xs Y).mpr h)

end BMSZ.Theory.Paper.JAMS
