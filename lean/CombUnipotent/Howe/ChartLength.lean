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
  chart_length (C := smoothCategory (b s z v).cover)
    (b s z v).chart (a s z v) (BMSZ.Howe.SmoothTower.finite _)

end GoodIntegral.OscillatorChoice
end BMSZ.Theory
