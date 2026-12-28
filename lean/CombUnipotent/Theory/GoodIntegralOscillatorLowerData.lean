import CombUnipotent.Theory.GoodIntegralOscillatorLowerSmooth

/-! # A one-group test for the transpose step of the residual sequence -/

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

open SiegelFrobenius SiegelResidual

theorem sequence (h : Tests Q hc)
    (evals : Evaluations Q.factors (Z Q hc)) (boundary : Boundary Q.factors)
    (test : Set (Q.R.G → ℂ)) (hs : 2 < Q.xs.sum → ∀ r, Regular Q hc r test)
    (hf : Factor Q.factors test)
    (closed : ClosedData Q.factors (Z Q hc)) (hu : Separate Q.factors)
    (hl : OppositeTypes Q.factors (Z Q hc))
    (length : AtMost (SiegelResidual.factor Q.factors).τ (Q.xs.sum + 1)) : Q.Rallis :=
  SiegelResidual.rallis Q hc (Z Q hc)
    ⟨evals,boundary,matched Q hc,simple_of_tests Q hc h,test,
      fun r ↦ duality Q hc r test h hs,hf,closed,hu,hl,length⟩

end LowerFamily
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
