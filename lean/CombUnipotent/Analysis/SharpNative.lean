import CombUnipotent.Analysis.IntegralTenGroups

/-! # The actual matrices use the full ordered nonnegative chamber -/

noncomputable section
namespace BMSZ.Analysis.Sharp
open RootDensity Polar Real MeasureTheory
open scoped Classical

open SectionTen.InductionStep
theorem full_chamber (S : ClassicalGroup) :
    (S.native.haar S.dg).region = ordered S.sig := by
  rfl

end BMSZ.Analysis.Sharp
