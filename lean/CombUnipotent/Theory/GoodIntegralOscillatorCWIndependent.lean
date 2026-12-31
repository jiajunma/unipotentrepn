import CombUnipotent.Theory.GoodIntegralOscillatorCWAdditive
import CombUnipotent.Theory.GoodIntegralOscillatorCWEndpoint

/-! # Only independence is needed for the common character space -/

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
variable (P : SiegelProblem)

variable (S : Set ClassicalGroup)

def support : LocalData where
  characters := fun G _ ↦ {X | TestSpaces S G X}

theorem support_characters (h : R ∈ S) :
    characters R ∈ (support S).characters R.G := TestSpaces.actual R h

theorem support_iff :
    Fact (LocalData.CharacterIndependentOn (support S)) ↔ ∀ R ∈ S, (characters R).Independent := by
  constructor
  · exact fun a R h ↦ a.out _ (support_characters S h)
  intro h
  constructor
  intro G _ X hX
  cases hX with
  | actual R hR => exact h R hR

theorem only_independence (hi : (characters P.R).Independent) (m : LiftMultiplicity P.R)
    (h : SiegelLength.Bounds P)
    (t : ∀ hc : P.s = .Cstar, LowerFamily.Tests P hc) : P.Rallis := by
  have : Fact (LocalData.CharacterIndependentOn (support {P.R})) :=
    (support_iff _).mpr (by rintro R hr; obtain rfl : R = P.R := hr; exact hi)
  exact comparison P m (support_characters (R := P.R) {P.R} rfl) h t

theorem from_independence (hi : (characters P.R).Independent)
    (h : SiegelLength.Bounds P) : P.Rallis :=
  only_independence P hi (ambient_multiplicity P.R) h (lower_tests P)

theorem star_independent (hi : (characters P.R).Independent) (hc : P.s = .Cstar) :
    ClosedSum P.factors := by
  have : Fact (LocalData.CharacterIndependentOn (support {P.R})) :=
    (support_iff _).mpr (by rintro R hr; obtain rfl : R = P.R := hr; exact hi)
  exact upper_star P (support_characters (R := P.R) {P.R} rfl) hc

end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
