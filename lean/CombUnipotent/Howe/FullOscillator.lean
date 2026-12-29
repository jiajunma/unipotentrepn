import CombUnipotent.Howe.FullCatalog

/-! # The normalized oscillator in the complete catalog -/

namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.FullCatalog
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.SectionTen.InductionStep
open BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Orbit BMSZ.Theory.GoodTower BMSZ.Theory.GoodCoinvariant BMSZ.Theory.GoodParameter
open BMSZ.Theory.InducedUnitary BMSZ.Theory.GoodIntegral
open BMSZ.Theory.GoodIntegral.OscillatorChoice BMSZ.Theory.GoodIntegral.OscillatorChoice.FullCatalog
open BMSZ.Theory.Langlands (pull)
open scoped Classical
set_option maxHeartbeats 1400000

/-- The original oscillator on every pair of valid signatures is unchanged. -/
theorem oscillator {D : LocalData} {M : Models} (b : Catalog D M)
    (s : Kind) (z w : Signs) (hz : Parameter.Valid s z) (hw : Parameter.Valid s.dual w) :
  (OscillatorChoice.models (FullCatalog.catalog b)).W s z w =
        (OscillatorChoice.models b).W s z w := by
  rw [OscillatorChoice.on_pair (FullCatalog.catalog b) hz hw, OscillatorChoice.on_pair b hz hw]
  rfl

end BMSZ.Theory.GoodIntegral.OscillatorChoice.FullCatalog
