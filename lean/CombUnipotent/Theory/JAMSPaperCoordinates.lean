import CombUnipotent.Theory.JAMSPaperRows

/-! # The two unitary rows and invariance of the kernel test before irreducibility -/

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

theorem unitary_ideal_iff (cv : Bool) (z : Signs) (xs : DualPart) (X : Action (Unitary cv z)) :
    SpecialUnitary cv z xs X ↔ PaperUnitary cv z xs X := by
  unfold SpecialUnitary PaperUnitary
  exact and_congr (typeA_ideal_iff unitaryMatrix xs X (unitary_differential_exists (X := X))) (unitary_genuine_iff X)

theorem classical_ideal_basis_iff {s : Signature} {X : Action (standardGroup s).G} (h :
    SmoothModerate (standardGroup s) (operators X)) (χ : TypeAPacket.Character ((family s.kind).U
    s.dim)) {b c : BasisAt s} (hb : Adapted b) (hc : Adapted c) :
    orbitIdeal (orbitCharacter χ) ≤ Annihilator.ideal (classicalDerived hb (X := X) h) ↔
      orbitIdeal (orbitCharacter χ) ≤ Annihilator.ideal (classicalDerived hc (X := X) h) := by
  have hs := (orbitIdeal_greatest χ).1.2.2
  constructor
  · intro hi
    rw [classical_derived_change hb (X := X) h hc]
    intro x hx
    apply Annihilator.mem.mpr
    intro y
    exact (Annihilator.mem.mp (hi (hs (basisTransition hb hc) x hx))) y
  · intro hi
    rw [classical_derived_change hc (X := X) h hb]
    intro x hx
    apply Annihilator.mem.mpr
    intro y
    exact (Annihilator.mem.mp (hi (hs (basisTransition hc hb) x hx))) y

end BMSZ.Theory.Paper.JAMS
