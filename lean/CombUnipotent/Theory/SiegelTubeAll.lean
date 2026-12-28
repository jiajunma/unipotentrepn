import CombUnipotent.Theory.SiegelTubeExact
import CombUnipotent.Theory.SiegelScopeActual

/-! # Single-factor length from local compact-type data in all six rows -/

noncomputable section

namespace BMSZ.Theory.SiegelTube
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


namespace AllRows

/-- For each row the only local representation-theoretic data in the
length upper bound are the compact labels and first-order transitions. -/
def Data : Prop := SiegelBarrier.Transitions P ∨ SiegelSteps.Transitions P ∨ Transitions P

theorem bounds (d : Data P) : SiegelLength.Bounds P := by
  rcases d with h|h|h
  · exact SiegelBarrier.bounds P h
  · exact SiegelSteps.bounds P h
  exact SiegelTube.bounds P h

theorem local_length (d : Data P) : SiegelScope.LocalLength P :=
  (SiegelScope.local_iff P).mpr (bounds P d)

theorem rallis (d : Data P) (c : CW.ClosedRange)
    (h : ∀ hc : P.s = .Cstar, LowerFamily.Tests P hc) : P.Rallis :=
  SiegelLength.rallis_of_bounds P (bounds P d) c h

theorem endpoint (d : Data P) (c : CW.ClosedRange) (hk : P.xs.sum = 2) : P.Rallis :=
  rallis P d c (fun hc ↦ LowerFamily.empty P hc hk)

theorem exact_length (d : Data P) (c : CW.ClosedRange)
    (h : ∀ hc : P.s = .Cstar, LowerFamily.Tests P hc) (i : Characters P.s) (r : ℕ) :
    AtMost (P.factors.series i).τ r ↔ SiegelLength.width P.s P.xs.sum (P.factors.ψ i) ≤ r := by
  rcases d with a|a|a
  · exact SiegelBarrier.exact_length P a c i r
  · exact SiegelSteps.exact_length P i a c r
  exact SiegelTube.exact_length P a c (h a.1) i r

end AllRows

end BMSZ.Theory.SiegelTube
