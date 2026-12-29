import CombUnipotent.Theory.GoodIntegralOscillatorLadderLower
import CombUnipotent.Theory.GoodIntegralOscillatorOrdinary

/-! # Applying ordinary finiteness to the normalized lower members -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Actual
open BMSZ.Analysis.SectionTen.InductionStep
open OscillatorChoice.Rallis ClassicalGroup.Family

theorem lower_of_ordinary (P : SiegelProblem) (hc : P.s = .Cstar)
    (h : ∀ hk j, (LowerFamily.problem P hc hk j).Ordinary) :
    LowerFamily.Tests P hc := by
  apply LowerFamily.tests_of_ordinary
  intro hk j
  exact h hk j _ _ (((LowerFamily.Z P hc).d j).D₀)
    (((LowerFamily.Z P hc).phase j).ambient.normalized _ _
      (LowerFamily.problem P hc hk j).appears.matching)

end BMSZ.Theory.GoodIntegral.Actual
