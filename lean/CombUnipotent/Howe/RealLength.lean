import CombUnipotent.Howe.ChartExact
import CombUnipotent.Howe.RealChart
import CombUnipotent.Howe.SmoothSeries

/-! # Finite length of a smooth category in real group coordinates -/

namespace BMSZ.Theory.GoodCoinvariant.Category.RealChart
open BMSZ.Theory BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup

/-- Transfer the actual smooth series through the equivalence on objects. -/
theorem finite {C : GoodCoinvariant.Category} (h : C.RealChart) :
  C.FiniteLength := by
  unfold GoodCoinvariant.Category.RealChart at h
  rcases h with ⟨S, d, i, hi⟩
  exact GoodCoinvariant.chart_length (C := smoothCategory d) (D := C) i hi
    (BMSZ.Howe.SmoothTower.finite d)

end BMSZ.Theory.GoodCoinvariant.Category.RealChart
