import CombUnipotent.Theory.SiegelLengthRallis

/-! # Only the ambient group of the given flag enters the comparison -/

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
attribute [local instance] StarExact.full_t2 dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
open SiegelResidual
variable (P : SiegelProblem)
open GoodIntegral.OscillatorChoice.Rallis

/-- Both statements concern one ambient real group. No choice of an oscillator
intertwiner or a subquotient of the Siegel series is part of this condition. -/
def OnGroup : Prop := CW.ClosedAt P.R ∧ LengthAt P.R

theorem by_bounds_at (c : CW.ClosedAt P.R) (ub : Bounds P)
    (tests : ∀ hc : P.s = .Cstar, LowerFamily.Tests P hc) : P.Rallis := by
  have high : ClosedSum P.factors :=
    c (CW.upper_module P.family) (CW.series_module P.factors)
  by_cases hc : P.s = .Cstar
  · let Z := LowerFamily.Z P hc
    have sm := LowerFamily.simple_of_tests P hc (tests hc)
    have pr := CW.ClosedAt.relations (R := P.R) c (CW.factor_module P.factors) (CW.lower_module Z)
    have low (L) (b : Nonempty (Dual P.factors L)) : ClosedLower Z L := by
      obtain ⟨f⟩ := b
      exact fun j ↦ c (.lift (Z.d j) (Z.phase j)) (CW.dual_module P.factors f)
    have cc : ClosedData P.factors Z := ⟨high,low,Relation.images pr⟩
    exact LowerFamily.by_closed P hc (tests hc) (SiegelBoundary.lower P hc Z)
      (SiegelBoundary.upper P) (SiegelPowers.separate P high)
      (SiegelPowers.disjoint P hc Z (LowerFamily.matched P hc) sm cc)
      (star P hc ub) high low pr
  have u : Coordinate P := fun _ i ↦ CW.ClosedAt.coordinate P.factors c i
  exact (SiegelTypes.by_length P hc high (SiegelPowers.upper P) (product P u ub)).rallis

theorem OnGroup.rallis (a : OnGroup P)
    (tests : ∀ hc : P.s = .Cstar, LowerFamily.Tests P hc) : P.Rallis :=
  by_bounds_at P a.1 (bounds_at P a.2) tests

theorem OnGroup.endpoint (a : OnGroup P) (hk : P.xs.sum = 2) : P.Rallis :=
  a.rallis P fun hc ↦ LowerFamily.empty P hc hk

end BMSZ.Theory.SiegelLength
