import CombUnipotent.Theory.MixedBoundFilteredEnvelope
import CombUnipotent.Theory.GoodOscillatorCatalog

/-! # Noetherianity on the fixed Lie model of the classical group -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis.SectionTen Analysis.SectionTen.Moment Analysis.SectionTen.InductionStep
open Module
open scoped Classical

open GoodOscillator GoodCoinvariant GoodParameter

variable {D : LocalData} {M : Models} {s : Analysis.Kind} {z : Orbit.Signs}
  {f : RealForm D M s z}

def form_filtration (t : AtGroup f) : Filtered f.R :=
  transport (envelope (realLie f.cover)) t.iso

theorem form_noetherian (t : AtGroup f) : IsNoetherianRing f.R :=
  noetherian (form_filtration t)

end BMSZ.Theory.MixedBound
