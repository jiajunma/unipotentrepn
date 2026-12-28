import CombUnipotent.Theory.SiegelGenerationRows
import CombUnipotent.Theory.GoodIntegralOscillatorTubeComplete
import CombUnipotent.Theory.SiegelSymActualSharp
import CombUnipotent.Theory.SiegelLengthOnGroup

/-! # The scalar bounds on all actual Siegel problems of the six families -/

noncomputable section

namespace BMSZ.Theory.SiegelLength
open Analysis Analysis.SectionTen.InductionStep ClassicalGroup
open Family Family.SiegelFactors
open GoodIntegral.OscillatorChoice.Rallis
open SiegelResidual
open scoped Classical

variable (P : SiegelProblem)

/-- An upper bound on every actual normalized scalar series. In particular
no bound on the larger class of abstract inducing planes is required. -/
theorem bounds_all : Bounds P := by
  by_cases h : P.s = .B ∨ P.s = .D
  · exact SiegelSymGeometry.bounds P h
  by_cases hc : P.s = .Cstar
  · exact Tube.complete_bounds P hc
  apply SiegelGeneration.bounds
  cases e : P.s <;> simp_all

theorem comparison_all (c : CW.ClosedAt P.R)
    (tests : ∀ hc : P.s = .Cstar, LowerFamily.Tests P hc) : P.Rallis :=
  by_bounds_at P c (bounds_all P) tests

/-- The converse uses the closed image comparison, and in the
quaternionic symplectic case the smaller oscillator tests. -/
theorem sharp_all (c : CW.ClosedRange)
    (tests : ∀ hc : P.s = .Cstar, LowerFamily.Tests P hc)
    (i : Characters P.s) (r : ℕ) :
    AtMost (P.factors.series i).τ r ↔ width P.s P.xs.sum (P.factors.ψ i) ≤ r := by
  by_cases h : P.s = .B ∨ P.s = .D
  · exact SiegelSymGeometry.exact_length P h c i r
  by_cases hc : P.s = .Cstar
  · simpa only [hc,width] using Tube.complete_exact P hc c (tests hc) i r
  refine SiegelGeneration.exact_length P ?_ c i r
  cases e : P.s <;> simp_all

end BMSZ.Theory.SiegelLength
