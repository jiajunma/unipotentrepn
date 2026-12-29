import CombUnipotent.Theory.GoodOscillatorAdjoint

/-! # Polar tangent matrices on the native real Lie algebra -/

noncomputable section

namespace BMSZ.Theory.GoodOscillator
open Analysis.SectionTen.InductionStep Analysis.Polar.Lie
open scoped Matrix.Norms.Operator

variable {S : ClassicalGroup} (a : S.CoverData)

def tangentMatrix (X : real S.space) : realLie a :=
  ⟨matrices S.space X.val,X.val,X.prop,rfl⟩

end BMSZ.Theory.GoodOscillator
