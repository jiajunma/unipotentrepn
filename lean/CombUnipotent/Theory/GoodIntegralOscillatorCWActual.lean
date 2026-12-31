import CombUnipotent.Howe.Ambient
import CombUnipotent.Theory.GoodIntegralOscillatorCWSeries

/-! # The comparison from scalar length and characters on phased diagrams -/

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
open SiegelFrobenius SiegelResidual
open Family.SiegelFactors
variable {D : LocalData}
    [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)] (P : SiegelProblem)
  (m : LiftMultiplicity P.R) (r : characters P.R ∈ D.characters P.R.G)
  (h : SiegelLength.Bounds P)

include m r h in
theorem comparison (tests : ∀ hc : P.s = .Cstar, LowerFamily.Tests P hc) : P.Rallis := by
  have high := upper P m r h
  by_cases hc : P.s = .Cstar
  · let Z := LowerFamily.Z P hc
    have sm := LowerFamily.simple_of_tests P hc (tests hc)
    have pr := relation P m r h Z sm
    have low := lower P m r Z sm
    have cc : ClosedData P.factors Z := ⟨high,low,Relation.images pr⟩
    exact LowerFamily.by_closed P hc (tests hc) (SiegelBoundary.lower P hc Z)
      (SiegelBoundary.upper P) (SiegelPowers.separate P high)
      (SiegelPowers.disjoint P hc Z (LowerFamily.matched P hc) sm cc)
      (SiegelLength.star P hc h) high low pr
  exact (SiegelTypes.by_length P hc high (SiegelPowers.upper P)
    (SiegelLength.product P (coordinates P m r h) h)).rallis

theorem rallis (r : characters P.R ∈ D.characters P.R.G)
    (h : SiegelLength.Bounds P)
    (tests : ∀ hc : P.s = .Cstar, LowerFamily.Tests P hc) : P.Rallis :=
  comparison P (ambient_multiplicity P.R) r h tests

end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
