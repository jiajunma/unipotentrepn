import CombUnipotent.Theory.SiegelScopeSeries

/-! # The length hypothesis can be restricted to the actual planes and characters -/

noncomputable section

namespace BMSZ.Theory.SiegelScope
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
open SiegelLength

/-- The full single-series condition on one actual plane, with
no assumption on parabolics or coverings outside the chosen row. -/
def LocalLength : Prop :=
  let p := P.factors.chart.frame.native
  ∀ (ψ ν : p.large →* ℂ) (L : Sections P.R), (plane p).Character P.s ψ →
    (plane p).Series ψ ν L → AtMost L.τ (width P.s P.xs.sum ψ)

theorem local_iff : LocalLength P ↔ Bounds P := by
  constructor
  · intro h i
    exact h (P.factors.ψ i) _ _ (character _ (P.factors.natural i)) (model P i)
  intro b ψ ν L h B
  obtain ⟨i,rfl,_⟩ := SiegelCharacter.complete P.factors ((natural_iff _).mp h)
  exact (same_length P.factors.chart (SiegelLength.positive P) B
    (P.factors.normalized i) _).mpr (b i)

theorem local_of_global (h : PrincipalLength) : LocalLength P :=
  (local_iff P).mpr (bounds P h)

end BMSZ.Theory.SiegelScope
