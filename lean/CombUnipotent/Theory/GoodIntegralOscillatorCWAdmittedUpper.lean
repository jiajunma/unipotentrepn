import CombUnipotent.Theory.GoodIntegralOscillatorCWAdmittedMaps

/-! # The upper comparison in the admissible test space -/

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
namespace Ordinary
attribute [local instance] dk_left locally σfinite ClassicalGroup.inv
  NativePlane.locally_small NativePlane.locally_large
variable (P : SiegelProblem)

variable {D : LocalData} [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
    (r : characters P.R ∈ D.characters P.R.G)

include r

theorem closed_upper : ClosedSum P.factors :=
  closed r (upper_module P.family) (series_module P.factors) (Exact.scalar_sum_rank P)
    (Exact.upper_bound P) (Exact.product_bound P)

theorem direct (hs : P.s ≠ .Cstar) : P.Rallis := by
  let e := fun i ↦ Classical.choice (copy P.factors i (SiegelBoundary.upper P))
  exact Exact.direct P hs e (closed_upper P r (SiegelFrobenius.joint P.factors e)
    (SiegelFrobenius.compatible P.factors e))

end Ordinary
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
