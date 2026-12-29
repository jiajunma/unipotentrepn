import CombUnipotent.Howe.AtlasChart
import CombUnipotent.Theory.QuotientTowers
import CombUnipotent.Howe.SmoothDuality

/-!
# Coordinates and finite length for every normalized smooth lift

The identity chart covers the entire atlas. The actual oscillator
comparison is only needed at allowed dual pairs.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis (Kind)
open Analysis.RootDensity Orbit Theory.GoodParameter Theory.GoodCoinvariant

theorem registered (P : Choices) : (models P).Registered where
  categories s z _ := atlas_chart s z
  pairs _ _ _ h := real_model P h

theorem from_pairs (P : Choices) : (tower P).FromPairs :=
  (registered P).tower (stable P)

end BMSZ.Howe.SmoothTower
