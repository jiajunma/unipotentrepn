import CombUnipotent.Howe.FullSmooth
import CombUnipotent.Howe.AtlasLabels
import CombUnipotent.Theory.GoodIntegralActualGroups

/-! # Complete smooth labels and actual representatives -/

namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.FullCatalog
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.SectionTen.InductionStep
open BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Orbit BMSZ.Theory.GoodTower BMSZ.Theory.GoodCoinvariant BMSZ.Theory.GoodParameter
open BMSZ.Theory.InducedUnitary BMSZ.Theory.GoodIntegral
open BMSZ.Theory.GoodIntegral.OscillatorChoice BMSZ.Theory.GoodIntegral.OscillatorChoice.FullCatalog
open BMSZ.Theory.Langlands (pull)
open scoped Classical
set_option maxHeartbeats 1400000

/-- An action on the old group has a unique new label exactly when it is smooth in the native chart. -/
theorem label_iff {D : LocalData} {M : Models} (b : Catalog D M)
    (s : Kind) (z : Signs) (v : Parameter.Valid s z) (X : BMSZ.Theory.Action (M.G s z)) :
  (∃! a, a ∈ (FullCatalog.full b).valid s z ∧ Nonempty (BMSZ.Theory.Action.Match X ((FullCatalog.full b).rep s z a))) ↔
        CasselmanWallach (b s z v).cover
          (operators (BMSZ.Theory.Langlands.pull (b s z v).chart.toMonoidHom X)) := by
  exact Representatives.identify_iff ((FullCatalog.full b).atlas s z) (b s z v).cover (b s z v).chart (FullCatalog.smooth b s z v) X

/-- The normalized pairs admit real models on every valid pair of signatures. -/
theorem registered {D : LocalData} {M : Models} (b : Catalog D M) :
  (OscillatorChoice.models (FullCatalog.catalog b)).Registered := by
  exact BMSZ.Theory.GoodIntegral.Actual.registered (FullCatalog.catalog b) (FullCatalog.smooth b)

/-- Every admitted representative at a valid signature has a series in the new atlas. -/
theorem series {D : LocalData} {M : Models} (b : Catalog D M)
    (s : Kind) (z : Signs) (v : Parameter.Valid s z)
    (a : (FullCatalog.full b).A) (ha : a ∈ (FullCatalog.full b).valid s z) :
  UnitaryLift.Series ((FullCatalog.full b).rep s z) ((FullCatalog.full b).valid s z) a := by
  exact OscillatorChoice.real_series (FullCatalog.catalog b) (FullCatalog.smooth b) s z v a ha

end BMSZ.Theory.GoodIntegral.OscillatorChoice.FullCatalog
