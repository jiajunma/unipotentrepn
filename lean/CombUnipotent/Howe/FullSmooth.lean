import CombUnipotent.Howe.FullCatalog

/-! # The category of the real catalog on valid signatures -/

namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.FullCatalog
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.SectionTen.InductionStep
open BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Orbit BMSZ.Theory.GoodTower BMSZ.Theory.GoodCoinvariant BMSZ.Theory.GoodParameter
open BMSZ.Theory.InducedUnitary BMSZ.Theory.GoodIntegral
open BMSZ.Theory.GoodIntegral.OscillatorChoice BMSZ.Theory.GoodIntegral.OscillatorChoice.FullCatalog
open BMSZ.Theory.Langlands (pull)
open scoped Classical
set_option maxHeartbeats 1400000

/-- Every action in the new category satisfies exactly the native conditions in the given chart. -/
theorem smooth {D : LocalData} {M : Models} (b : Catalog D M) :
  OscillatorChoice.SmoothAtlas (FullCatalog.catalog b) := by
  intro s z v X
  let Y : BMSZ.Theory.Action (M.G s z) := X
  let P : FullCatalog.Fiber (M.G s z) → Prop :=
    fun F ↦ BMSZ.Theory.Langlands.pull F.chart.toMonoidHom Y ∈ F.atlas.cw
  have eq : FullCatalog.fiber b s z = FullCatalog.native (b s z v) := by
    unfold FullCatalog.fiber
    exact dif_pos v
  have ht : P (FullCatalog.fiber b s z) ↔ P (FullCatalog.native (b s z v)) :=
    iff_of_eq (congrArg P eq)
  exact ((FullCatalog.atlas_exists b s z).choose_spec Y).trans ht

end BMSZ.Theory.GoodIntegral.OscillatorChoice.FullCatalog
