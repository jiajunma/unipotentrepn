import CombUnipotent.Theory.GoodIntegralOscillatorCWGraphs
import CombUnipotent.Theory.GoodIntegralOscillatorCWTest

/-! # Quaternionic Rallis comparison using only the required lower tests -/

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

theorem by_full (h : Tests Q hc)
    (length : AtMost (SiegelResidual.factor Q.factors).τ (Q.xs.sum + 1))
    (c : CW.FullAt Q.R) : Q.Rallis := by
  have hr := sum_rank Q hc h
  have D := c.data Q.factors (Z Q hc) hr
  exact by_closed Q hc h (SiegelBoundary.lower Q hc (Z Q hc)) (SiegelBoundary.upper Q)
    (SiegelPowers.separate Q D.upper)
    (SiegelPowers.disjoint Q hc (Z Q hc) (matched Q hc) (simple_of_tests Q hc h) D)
    length D.upper D.lower (c.projections Q.factors (Z Q hc) hr)

include hc in
theorem at_two_full (hk : Q.xs.sum = 2)
    (length : AtMost (SiegelResidual.factor Q.factors).τ 3)
    (c : CW.FullAt Q.R) : Q.Rallis :=
  by_full Q hc (empty Q hc hk) (by rwa [hk]) c

end LowerFamily
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
