import CombUnipotent.Theory.GoodOscillatorMatrixModel

/-! # The selected ideal in an oscillator realization -/

namespace BMSZ.Theory.GoodOscillator.Realization
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.SectionTen
open BMSZ.Analysis.SectionTen.InductionStep
open GoodParameter GoodOscillator BMSZ.Orbit
open BMSZ.Theory.Paper.JAMS BMSZ.Theory.Paper.JAMS.Family
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 1100000

/-- Full-center Duflo on the original oscillator chart. -/
theorem duflo {S : ClassicalGroup} {B : Type} [Ring B] [Algebra ℂ B]
    {D : Directions S.G B} (v : Realization S D) :
  TypeAPacket.Duflo B := by
  exact group_duflo S (BMSZ.Theory.Paper.Howe.complexChart v)

/-- The chosen ideal for any proof of uniqueness is the pullback of the matrix ideal. -/
theorem real_maximal {S : ClassicalGroup} {B : Type} [Ring B] [Algebra ℂ B]
    {D : Directions S.G B} (v : Realization S D)
    (h : TypeAPacket.Duflo B) (χ : TypeAPacket.Character B) :
  TypeAPacket.maximal h χ =
        v.matrix_model.toRingEquiv.mapTwoSidedIdeal.symm
          (TypeAPacket.maximal (BMSZ.Theory.Paper.JAMS.Family.duflo (family S.sig.kind) S.sig.dim)
            (pullCharacter v.matrix_model.symm χ)) := by
  have a := TypeAPacket.maximal_comap v.matrix_model
    (BMSZ.Theory.Paper.JAMS.Family.duflo (family S.sig.kind) S.sig.dim)
    (pullCharacter v.matrix_model.symm χ)
  rw [pullCharacter_symm] at a
  exact a

end BMSZ.Theory.GoodOscillator.Realization
