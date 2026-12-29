import CombUnipotent.Howe.Combined
import CombUnipotent.Howe.ChartCategory
import CombUnipotent.Theory.GoodIntegralActualGood

/-!
# The good parameter theorem with the Howe fields discharged

On a real catalog with the native smooth categories the existing
combined scope suffices after deleting the pair and joint assumptions.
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

theorem real_inputs_iff :
    LocalAssumptions (inputs b a k w t (real_weak b a) c) ↔
      LocalAssumptions (remaining (inputs b a k w t (real_weak b a) c)) ∧
      Transfers (inputs b a k w t (real_weak b a) c) :=
  combined_iff_real (onWall b a k w) a (differential b a k w t) (weak b a k w (real_weak b a)) c

/-- The unmodified conclusion at the parameter. The remaining inputs
include Przebinda's identity on the same rows as the joint quotients. -/
theorem theorem_2_1_good_real
    [z : LocalAssumptions (remaining (inputs b a k w t (real_weak b a) c))]
    (u : Transfers (inputs b a k w t (real_weak b a) c)) :
    ConclusionAt (onWall b a k w) a (differential b a k w t)
      (weak b a k w (real_weak b a)) c k (z := (real_inputs_iff b a k w t c).mpr ⟨z,u⟩) :=
  theorem_2_1_good b a k w t (real_weak b a) c (z := (real_inputs_iff b a k w t c).mpr ⟨z,u⟩)

end BMSZ.Theory.GoodIntegral.Actual.GoodRows
