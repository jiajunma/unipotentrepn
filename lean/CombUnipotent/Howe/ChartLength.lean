import CombUnipotent.Howe.RealCatalog
import CombUnipotent.Howe.RealLength

/-!
# Finite length through the given real group charts

Only signatures used by the parameter space carry real form data.
For those signatures pull a native composition series back to the
group in the catalog. The maps on the Fréchet spaces are unchanged.
-/

noncomputable section
namespace BMSZ.Theory
namespace GoodIntegral.OscillatorChoice
open Analysis GoodCoinvariant GoodParameter GoodTower Orbit
open Analysis.SectionTen.InductionStep.ClassicalGroup

/-- Each valid entry identifies the category in the supplied cover coordinates. -/
theorem real_chart {D : LocalData} {M : GoodCoinvariant.Models} (b : GoodParameter.Catalog D M)
    (a : SmoothAtlas b) (s : Kind) (z : Signs) (v : Parameter.Valid s z) :
  (GoodCoinvariant.category (M.atlas s z)).RealChart := by
  let f := b s z v
  exact ⟨f.base, f.cover, f.chart, a s z v⟩

variable {D : LocalData} {M : Models} (b : Catalog D M)

theorem real_length (a : SmoothAtlas b) (s z) (v : Parameter.Valid s z) :
    (category (M.atlas s z)).FiniteLength :=
  (real_chart b a s z v).finite

/-- Use the prescribed representative at the top and the atlas at every other term. -/
theorem real_series {D : LocalData} {M : GoodCoinvariant.Models} (b : GoodParameter.Catalog D M)
    (a : SmoothAtlas b) (s : Kind) (z : Signs) (v : Parameter.Valid s z)
    (x : M.A) (hx : x ∈ M.valid s z) :
  UnitaryLift.Series (M.rep s z) (M.valid s z) x := by
  exact GoodCoinvariant.series (M.atlas s z) (real_length b a s z v) x hx

end GoodIntegral.OscillatorChoice
end BMSZ.Theory
