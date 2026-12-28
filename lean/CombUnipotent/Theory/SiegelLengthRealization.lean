import CombUnipotent.Theory.SiegelLengthNormalized

/-! # Verification of the scalar-series model and the classical length hypotheses -/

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

variable (i : Characters P.s)

theorem positive : 0 < P.R.sig.dim :=
  SiegelCharacter.ambient_positive P.setup (Submodule.zero_mem _) P.family P.factors.k

def model :
    (plane P.factors.chart.frame.native).Series (P.factors.ψ i)
      (P.factors.chart.frame.native.char (P.factors.ψ i)) (P.factors.series i) where
  normalized := normalized _ (positive P) _
  compact := (P.factors.normalized i).compact
  injective := (P.factors.normalized i).inj
  full := (P.factors.normalized i).full
  formula := (P.factors.normalized i).formula

theorem inducing (t : P.factors.chart.frame.native.large) :
    ‖P.factors.ψ i t‖ =
      ‖(plane P.factors.chart.frame.native).det t‖ ^ parameter P.s := by
  let p := P.factors.chart.frame.native
  have e := (P.factors.natural i).power.exponent _ _ _ _ _ _ t
  rw [← p.siegel_block] at e
  exact e

theorem total (t : P.factors.chart.frame.native.large) :
    ‖P.factors.chart.frame.native.char (P.factors.ψ i) t‖ =
      ‖(plane P.factors.chart.frame.native).det t‖ ^ ((P.xs.sum : ℝ)/2) :=
  SiegelCharacter.weight _ P.setup (Submodule.zero_mem _) (P.factors.natural i) t

theorem factor_bound_at (h : LengthAt P.R) :
    AtMost (P.factors.series i).τ (width P.s P.xs.sum (P.factors.ψ i)) := by
  exact h (plane P.factors.chart.frame.native) (P.factors.ψ i)
    (P.factors.chart.frame.native.char (P.factors.ψ i)) (P.factors.series i)
    (admitted P) (character P.factors.chart.frame.native (P.factors.natural i)) (model P i)

theorem factor_bound (h : PrincipalLength) :
    AtMost (P.factors.series i).τ (width P.s P.xs.sum (P.factors.ψ i)) :=
  factor_bound_at P i h

theorem bounds_at (h : LengthAt P.R) : Bounds P :=
  fun j ↦ factor_bound_at P j h

theorem bounds (h : PrincipalLength) : Bounds P := bounds_at P h

end BMSZ.Theory.SiegelLength
