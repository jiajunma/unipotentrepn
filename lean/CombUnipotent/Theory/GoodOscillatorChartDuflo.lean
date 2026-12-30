import CombUnipotent.Theory.GoodOscillatorDuflo

/-! # The actual full central character on a chart of the real oscillator -/

namespace BMSZ.Theory.GoodOscillator.AtGroup
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.SectionTen
open BMSZ.Analysis.SectionTen.InductionStep
open GoodParameter GoodOscillator BMSZ.Orbit
open BMSZ.Theory.Paper.JAMS BMSZ.Theory.Paper.JAMS.Family
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 1100000

/-- Full-center uniqueness for the chart, independently of any parameter. -/
theorem duflo {D : LocalData} {M : GoodCoinvariant.Models} {s : Kind} {z : Signs}
    {f : RealForm D M s z} (u : AtGroup f) :
  TypeAPacket.Duflo f.R := by
  exact u.realization.duflo

/-- At a Cartan list of the prescribed length the chart ideal is the matrix pullback. -/
theorem chart_maximal {D : LocalData} {M : GoodCoinvariant.Models} {s : Kind} {z : Signs}
    {f : RealForm D M s z} (u : AtGroup f)
    (l : List ℂ) (hl : l.length = f.base.sig.dim / 2) :
  TypeAPacket.maximal u.realization.duflo (f.hc l hl) =
    u.realization.matrix_model.toRingEquiv.mapTwoSidedIdeal.symm
      (TypeAPacket.maximal (BMSZ.Theory.Paper.JAMS.Family.duflo
        (family f.base.sig.kind) f.base.sig.dim)
        (pullCharacter u.realization.matrix_model.symm (f.hc l hl))) := by
  exact u.realization.real_maximal u.realization.duflo (f.hc l hl)

end BMSZ.Theory.GoodOscillator.AtGroup
