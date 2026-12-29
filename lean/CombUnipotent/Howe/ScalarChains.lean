import CombUnipotent.Howe.ChainsOfBound
import CombUnipotent.Theory.SiegelBoundsAll
import CombUnipotent.Theory.SiegelScopeBounds

/-! # Chain conditions on natural scalar sections on the chosen Siegel plane -/

namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.SectionTen.InductionStep
open BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Family

/-- The natural characters on the actual plane give both chain conditions, in every realization. -/
theorem actual_scalar_chains (P : Family.SiegelProblem)
    {ψ : P.factors.chart.frame.native.large →* ℂ} {L : Sections P.R}
    (b : ScalarSection P.factors.chart ψ L)
    (h : P.factors.chart.frame.native.Natural ψ) :
  ACC L.τ ∧ WellFounded ((· < ·) : Invariant L.τ → _ → Prop) := by
  have localBound := (SiegelScope.local_iff P).2 (SiegelLength.bounds_all P)
  have hs := SiegelScope.series P.factors.chart (SiegelLength.positive P) b
  exact SiegelResidual.chains_of_bound (t := L.τ) (localBound ψ _ L ((SiegelScope.natural_iff _).2 h) hs)

end BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW
