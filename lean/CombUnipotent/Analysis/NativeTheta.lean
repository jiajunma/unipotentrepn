import CombUnipotent.Analysis.NativePair
import CombUnipotent.Theory.GoodIntegralOscillatorAction
import CombUnipotent.Theory.WavefrontGermActions

/-! # The single-pair scope used by the conditional theorems -/

namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
open Theory

variable {S A : ClassicalGroup} (P : SchrödingerPair S A)

/-- A singleton scope for the registered closure statement. -/
noncomputable def howeData : LocalData where
  howePairs := {P.howePair}

theorem howe_scope (Q : GoodCoinvariant.Pair) : Q ∈ P.howeData.howePairs ↔ Q = P.howePair :=
  Iff.rfl

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
