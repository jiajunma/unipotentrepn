import CombUnipotent.Howe.FullLabels
import CombUnipotent.Howe.FullOscillator
import CombUnipotent.Theory.TowerFromPairs

/-! # Howe duality on the complete quotient tower -/

namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.FullCatalog
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.SectionTen.InductionStep
open BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Orbit BMSZ.Theory.GoodTower BMSZ.Theory.GoodCoinvariant BMSZ.Theory.GoodParameter
open BMSZ.Theory.InducedUnitary BMSZ.Theory.GoodIntegral
open BMSZ.Theory.GoodIntegral.OscillatorChoice BMSZ.Theory.GoodIntegral.OscillatorChoice.FullCatalog
open BMSZ.Theory.Langlands (pull)
open scoped Classical
set_option maxHeartbeats 1400000

/-- The same quotient has smooth full lifts, both directions of uniqueness and the multiplicity bound. -/
theorem quotient_graph {D : LocalData} {M : Models} (b : Catalog D M) :
  let T := (OscillatorChoice.models (FullCatalog.catalog b)).tower (FullCatalog.registered b).stable
  T.FromPairs ∧ T.HoweCW ∧ T.HoweDuality ∧ T.HoweMultiplicity := by
  let r := FullCatalog.registered b
  exact ⟨r.tower r.stable, (r.tower r.stable).closed, r.duality r.stable, r.multiplicity r.stable⟩

end BMSZ.Theory.GoodIntegral.OscillatorChoice.FullCatalog
