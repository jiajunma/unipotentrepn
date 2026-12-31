import CombUnipotent.Theory.GoodIntegralOscillatorCWAdmittedPull

/-! # The transpose graph requires only the scalar target rank -/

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

open LowerFamily

variable {D : LocalData}
    [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)] (r : characters P.R ∈ D.characters P.R.G)
  (hc : P.s = .Cstar) (h : LowerFamily.Tests P hc) (j : Lower P.xs)
  {L : Sections P.R} (B : Dual P.factors L)
  (e : SiegelResidual.Image P.factors (Z P hc) B (SiegelResidual.reverse j))
include r h

theorem scalar_projection :
    Relation.LeftClosed (SiegelResidual.factor P.factors).τ
      (SiegelResidual.row (Z P hc) j) := by
  have t := factor_module P.factors
  have u := ModuleOf.lift ((Z P hc).d j) ((Z P hc).phase j)
  exact left_closed r t u (scalar_rank (SiegelResidual.chart P.factors) t)
    (SiegelLength.star P hc (SiegelLength.bounds_all P))
    (irreducible_bound u (simple_of_tests P hc h j))

theorem projection :
    Nonempty (SiegelResidual.Projection P.factors (Z P hc) B j (finite_dual P hc j h) e) := by
  have : BaireSpace (SiegelResidual.factor P.factors).X := frechet_baire _
  have ht := Relation.principal (SiegelResidual.chart P.factors) (P.factors.natural _).continuous
  obtain ⟨p,hp,he⟩ := Relation.transpose (π := (SiegelResidual.factor P.factors).τ)
    (paired P hc j h) (integral_continuous _ _ _ _ e) (integral_adjoint _ _ _ _ e)
    (complete ((Z P hc).d j).ambient) (scalar_projection P r hc h j)
    (compact_smoothing P hc j h) (accepts_compact ht) ht P.R.native.separates
  exact ⟨p,hp,he⟩

end Ordinary
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
