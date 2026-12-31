import CombUnipotent.Theory.GoodIntegralOscillatorCWAdmittedFiniteOrder

/-! # The Rallis comparison from the ordinary distribution trace alone -/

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

theorem independent_of_order (χ : Distribution R)
    (h : ∀ A, Admitted R A → A.Simple → TraceDistribution (R := R) (classical χ) A)
    (hi : (classical χ).space.Independent) : (characters R).Independent := by
  intro I π a s e
  exact TraceDistribution.independent_on π a s e (classical χ)
    (fun i ↦ ⟨a i,h _ (a i) (s i)⟩) hi

variable {D : LocalData} [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]

theorem support_of_distributions (S : Set ClassicalGroup)
    (h : ∀ R ∈ S, distributionFamilies D R) : Fact (LocalData.CharacterIndependentOn (support S)) :=
  (support_iff S).mpr fun R hR ↦ independent_of_distributions (h R hR)

theorem comparison_of_distributions (h : distributionFamilies D P.R)
    (t : ∀ hc : P.s = .Cstar, LowerFamily.Tests P hc) : P.Rallis :=
  comparison_of_independent P (independent_of_distributions h) t

theorem closed_upper_of_distributions (h : distributionFamilies D P.R) :
    ClosedSum P.factors :=
  closed_upper_of_independent P (independent_of_distributions h)

theorem comparison_of_order (χ : Distribution P.R)
    (h : ∀ A, Admitted P.R A → A.Simple → TraceDistribution (R := P.R) (classical χ) A)
    (hi : (classical χ).space.Independent)
    (t : ∀ hc : P.s = .Cstar, LowerFamily.Tests P hc) : P.Rallis :=
  comparison_of_independent P (independent_of_order χ h hi) t

end Ordinary
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
