import CombUnipotent.Howe.ReversedOscillator
import CombUnipotent.Howe.SourceDuality

/-!
# The same normalized Schrödinger representation in the opposite order

The source and target real groups, projection maps and cover proofs are
literally interchanged. No uniqueness theorem for abstract oscillators
or change of the real signatures is needed.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
open Heisenberg Theory Theory.GoodCoinvariant

variable {S A : ClassicalGroup} (P : SchrödingerPair S A)

def reversed : SchrödingerPair A S where
  target := P.source
  source := P.target
  dual := by rw [P.dual,Orbit.dual_dual]
  dim := P.dim
  ω := P.ω.reversed
  model := P.model.reversed
  normalized := P.normalized.reversed

theorem reversed_target (g : A.G) (w : Model P.dim) :
    P.reversed.targetOperators g w = bar (P.sourceOperators g (bar w)) := rfl

theorem reversed_source (g : S.G) (w : Model P.dim) :
    P.reversed.sourceOperators g w = bar (P.targetOperators g (bar w)) := rfl

theorem reversed_joint (g : A.G) (h : S.G) (w : Model P.dim) :
    P.reversed.howePair.W.act (g,h) w = bar (P.howePair.W.act (h,g) (bar w)) := rfl

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
