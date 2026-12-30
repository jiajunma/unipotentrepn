import CombUnipotent.Howe.NaturalReduction
import CombUnipotent.Howe.ScalarChains

/-! # Both scalar characters on a specified Siegel problem -/

namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.SectionTen.InductionStep
open BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Family
open BMSZ.Analysis.SectionTen BMSZ.Analysis.OpenCell BMSZ.Analysis.OpenCell.Compact
open BMSZ.Analysis.QuotientDual BMSZ.Analysis.StarExact MeasureTheory
open BMSZ.Theory.GoodIntegral BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis
open scoped Classical ComplexConjugate
attribute [local instance] dk_compact dk_count dk_right dk_finite dk_open
open BMSZ.Analysis.OpenCell.Compact.Diagonal.Forms
set_option maxHeartbeats 2500000
open BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW

/-- All realizations on the chosen plane, including the reciprocal of a nonunitary character. -/
theorem actual_chains (P : Family.SiegelProblem)
    {ψ ξ : P.factors.chart.frame.native.large →* ℂ} {L : Sections P.R}
    (b : ScalarSection P.factors.chart ξ L)
    (n : P.factors.chart.frame.native.Natural ψ)
    (c : ξ = ψ ∨ ξ = reciprocal ψ) :
  ACC L.τ ∧ WellFounded ((· < ·) : Invariant L.τ → _ → Prop) := by exact chains_of_natural b n c (fun {_} S ↦ actual_scalar_chains P S n)

end BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW
