import CombUnipotent.Theory.GoodIntegralOscillatorCWLocalMaps

/-! # The direct Rallis comparison from character independence alone -/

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

variable {D : LocalData} [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
    (r : characters P.R ∈ D.characters P.R.G)

theorem upper_bound :
    AtMost (piAct P.family.action) (SiegelCriterion.length P.s P.xs.sum) := by
  let e := fun i ↦ Classical.choice (copy P.factors i (SiegelBoundary.upper P))
  exact LocalImage.bounded (upper_module P.family) (series_module P.factors)
    (scalar_sum_rank P) (SiegelFrobenius.joint P.factors e) (SiegelFrobenius.compatible P.factors e)
    (joint_injective P e) (product_bound P)

include r in
theorem closed_upper : ClosedSum P.factors :=
  LocalImage.closed r (upper_module P.family) (series_module P.factors)
    (upper_bound P) (product_bound P)

include r in
theorem ordinary (hs : P.s ≠ .Cstar) : P.Rallis := by
  let e := fun i ↦ Classical.choice (copy P.factors i (SiegelBoundary.upper P))
  exact direct P hs e (closed_upper P r (SiegelFrobenius.joint P.factors e)
    (SiegelFrobenius.compatible P.factors e))

theorem of_independent (h : (characters P.R).Independent) (hs : P.s ≠ .Cstar) : P.Rallis := by
  have : Fact (LocalData.CharacterIndependentOn (support {P.R})) :=
    (support_iff _).mpr (by rintro R hr; obtain rfl : R = P.R := hr; exact h)
  exact ordinary P (support_characters (R := P.R) {P.R} rfl) hs

end Exact
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
