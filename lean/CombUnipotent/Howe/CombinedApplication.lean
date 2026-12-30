import CombUnipotent.Howe.Combined
import CombUnipotent.Howe.ChartCategory
import CombUnipotent.Theory.GoodIntegralActualGood

/-!
# The good parameter theorem with the Howe fields discharged

On a real catalog with the native smooth categories the existing
combined scope suffices for the pair, joint and transfer arguments.
Both the preliminary scope and the conclusion use the same group charts.
-/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.Actual.GoodRows
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open GoodTower GoodCoinvariant GoodParameter GoodOscillator
open OscillatorChoice (SmoothAtlas real_weak)
open scoped Classical

variable {D : LocalData} {M : Models} (b : Catalog D M)

variable (a : SmoothAtlas b) (k : Parameter) (w : WallAt b a k) (t : LieModels b)
  (c : Cycles b a k w t (real_weak b a))

/-- The original good-parameter conclusion. Each real row has
the matrix chart and the two vacuum lines used to prove central transfer. -/
theorem theorem_2_1_good_real
    [z : LocalAssumptions (inputs b a k w t (real_weak b a) c)] :
    ConclusionAt (onWall b a k w) a (differential b a k w t)
      (weak b a k w (real_weak b a)) c k (z := z) :=
  theorem_2_1_good b a k w t (real_weak b a) c (z := z)

end BMSZ.Theory.GoodIntegral.Actual.GoodRows
