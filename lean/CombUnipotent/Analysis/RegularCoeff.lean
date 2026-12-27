import CombUnipotent.Analysis.Positive

/-!
# A coefficient of the left regular representation
-/

noncomputable section
namespace BMSZ.Analysis.Positive
open MeasureTheory

def regCoeff {G : Type*} [Group G] [MeasurableSpace G] (dg : Measure G)
    (f h : G → ℂ) (g : G) : ℂ :=
  ∫ x, star (f x) * h (g⁻¹ * x) ∂dg

end BMSZ.Analysis.Positive
