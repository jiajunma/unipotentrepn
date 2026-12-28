import CombUnipotent.Theory.SiegelLengthRealization
import CombUnipotent.Theory.GoodIntegralOscillatorCWLength

/-! # The Rallis comparison from individual degenerate-series lengths -/

noncomputable section

namespace BMSZ.Theory.SiegelLength
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelFrobenius
open Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open StarExact.IntegralTests
open SiegelSeed Diagonal.Forms
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
open SiegelResidual
variable (P : SiegelProblem)
open GoodIntegral.OscillatorChoice.Rallis

theorem coordinate (c : CW.ClosedRange) : Coordinate P :=
  fun _ j ↦ c.coordinate P.factors j

/-- In the quaternionic symplectic row the smaller family appears only
if its dimension is positive. For all other rows there is no such test. -/
theorem rallis_of_bounds (b : Bounds P) (c : CW.ClosedRange)
    (tests : ∀ hc : P.s = .Cstar, LowerFamily.Tests P hc) : P.Rallis := by
  by_cases hc : P.s = .Cstar
  · exact LowerFamily.from_length P hc (tests hc) (star P hc b) c
  exact (SiegelTypes.by_length P hc (c.upper P.factors) (SiegelPowers.upper P)
    (product P (coordinate P c) b)).rallis

theorem rallis (h : PrincipalLength) (c : CW.ClosedRange)
    (tests : ∀ hc : P.s = .Cstar, LowerFamily.Tests P hc) : P.Rallis :=
  rallis_of_bounds P (bounds P h) c tests

theorem endpoint (hk : P.xs.sum = 2) (h : PrincipalLength) (c : CW.ClosedRange) :
    P.Rallis :=
  rallis P h c (fun hc ↦ LowerFamily.empty P hc hk)

theorem direct (hs : P.s ≠ .Cstar) (h : PrincipalLength) (c : CW.ClosedRange) :
    P.Rallis :=
  rallis P h c (fun hc ↦ (hs hc).elim)

end BMSZ.Theory.SiegelLength
