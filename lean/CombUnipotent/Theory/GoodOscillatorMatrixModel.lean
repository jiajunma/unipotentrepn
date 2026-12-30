import CombUnipotent.Theory.JAMSGroupDuflo
import CombUnipotent.Theory.GoodOscillatorCatalog
import CombUnipotent.Howe.WeylRealCenter

/-! # The full complex enveloping algebra of an actual oscillator chart -/

noncomputable section

namespace BMSZ.Theory.GoodOscillator.Realization
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.SectionTen
open BMSZ.Analysis.SectionTen.InductionStep
open GoodParameter GoodOscillator BMSZ.Orbit
open BMSZ.Theory.Paper.JAMS BMSZ.Theory.Paper.JAMS.Family
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 1100000

/-- Use the original real chart and one change of basis on its defining space. -/
def matrix_model {S : ClassicalGroup} {B : Type} [Ring B] [Algebra ℂ B]
    {D : Directions S.G B} (v : Realization S D) :
    B ≃ₐ[ℂ] (family S.sig.kind).U S.sig.dim :=
  (BMSZ.Theory.Paper.Howe.complexChart v).trans (groupEnveloping S)

end BMSZ.Theory.GoodOscillator.Realization
