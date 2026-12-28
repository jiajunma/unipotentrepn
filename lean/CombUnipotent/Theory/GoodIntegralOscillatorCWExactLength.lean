import CombUnipotent.Theory.GoodIntegralOscillatorCWLowerExact

/-! # All six actual scalar lengths without a comparison hypothesis -/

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


open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open StarExact.IntegralTests
open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open InducedUnitary (operators)

namespace CW.Images
attribute [local instance] dk_inv
variable {R : ClassicalGroup}
open WavefrontRow.Incidence.Germs (action)
open Moment
variable {A B : Theory.Action R.G}
open SiegelResidual
open SiegelFrobenius Family.SiegelFactors
open Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open SiegelSeed Diagonal.Forms
namespace Exact
attribute [local instance] dk_left locally σfinite ClassicalGroup.inv
  NativePlane.locally_small NativePlane.locally_large
variable (P : SiegelProblem)

theorem residual (hc : P.s = .Cstar) :
    Chain (SiegelResidual.factor P.factors).τ ⊥ ⊤ (P.xs.sum+1) := by
  let Z := LowerFamily.Z P hc
  obtain ⟨L,⟨B⟩⟩ := Directional.reciprocal_exists (SiegelResidual.chart P.factors)
    (P.factors.natural _).continuous
  let e := fun r ↦ Classical.choice
    (SiegelResidual.image P.factors Z B r (SiegelBoundary.lower P hc Z))
  exact full_chain P Z B e hc (LowerFamily.matched P hc)

theorem sharp_all (i : Characters P.s) (n : ℕ) :
    AtMost (P.factors.series i).τ n ↔
      SiegelLength.width P.s P.xs.sum (P.factors.ψ i) ≤ n := by
  by_cases hc : P.s = .Cstar
  · refine ⟨fun e ↦ ?_,fun h _ c ↦ (SiegelLength.bounds_all P i _ c).trans h⟩
    rw [SiegelTube.unique P hc i] at e
    simpa only [hc,SiegelLength.width] using e _ (residual P hc)
  exact direct_length P hc i n

end Exact
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
