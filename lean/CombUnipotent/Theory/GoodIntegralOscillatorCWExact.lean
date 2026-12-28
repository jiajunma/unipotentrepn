import CombUnipotent.Theory.GoodIntegralOscillatorCWRanges

/-! # The residual exact sequence with a single closed-image input -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

variable {S R : ClassicalGroup} {n : ℕ} {Ω : Oscillator (R.G × S.G) n}
open RootDensity ActualMargins
open Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open ClassicalGroup.Family

namespace LowerFamily

open ClassicalGroup.Family.SiegelFactors

variable (Q : SiegelProblem) (hc : Q.s = .Cstar)
open SiegelResidual (reverse)
open Rallis.Opposite
open SiegelResidual SiegelFrobenius

theorem by_cw (h : Tests Q hc)
    (evals : Evaluations Q.factors (Z Q hc)) (boundary : Boundary Q.factors)
    (hu : Separate Q.factors) (hl : OppositeTypes Q.factors (Z Q hc))
    (length : AtMost (SiegelResidual.factor Q.factors).τ (Q.xs.sum + 1))
    (c : CW.ClosedRange) : Q.Rallis :=
  by_closed Q hc h evals boundary hu hl length (c.upper Q.factors)
    (c.lower Q.factors (Z Q hc)) (c.projections Q.factors (Z Q hc))

end LowerFamily
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
