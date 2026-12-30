import CombUnipotent.Howe.FullLabels
import CombUnipotent.Howe.FullOscillator
import CombUnipotent.Theory.TowerFromPairs

/-! # Old representatives in the full smooth catalog -/

namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.FullCatalog
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.SectionTen.InductionStep
open BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Orbit BMSZ.Theory.GoodTower BMSZ.Theory.GoodCoinvariant BMSZ.Theory.GoodParameter
open BMSZ.Theory.InducedUnitary BMSZ.Theory.GoodIntegral
open BMSZ.Theory.GoodIntegral.OscillatorChoice BMSZ.Theory.GoodIntegral.OscillatorChoice.FullCatalog
open BMSZ.Theory.Langlands (pull)
open scoped Classical
set_option maxHeartbeats 1400000

/-- An old representative has exactly one matching label precisely under the native smooth test. -/
theorem old_label_iff {D : LocalData} {M : Models} (b : Catalog D M)
    (s : Kind) (z : Signs) (v : Parameter.Valid s z) (a : M.A) :
  (∃! y, y ∈ (FullCatalog.full b).valid s z ∧ Nonempty (BMSZ.Theory.Action.Match (M.rep s z a) ((FullCatalog.full b).rep s z y))) ↔
        CasselmanWallach (b s z v).cover
          (operators (BMSZ.Theory.Langlands.pull (b s z v).chart.toMonoidHom (M.rep s z a))) := by
  exact FullCatalog.label_iff b s z v (M.rep s z a)

end BMSZ.Theory.GoodIntegral.OscillatorChoice.FullCatalog
