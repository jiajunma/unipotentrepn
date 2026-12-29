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
variable {D : LocalData} [LocalAssumptions D] (P : SiegelProblem)
  (m : LiftMultiplicity P.R) (r : characters P.R ∈ D.characters P.R.G)
  (h : SiegelLength.Bounds P)

theorem attach (D : LocalData) [a : LocalAssumptions D]
    (hi : (characters R).Independent) : LocalAssumptions (withTests D R) := by
  refine { a with characterIndependent := ?_, characterAdditive := ?_ }
  · intro G _ X hx
    rcases hx with hx|hx
    · exact a.characterIndependent _ hx
    cases hx with
    | actual S hS =>
      obtain rfl : S = R := hS
      exact hi
  intro G _ X hx
  rcases hx with hx|hx
  · exact a.characterAdditive _ hx
  cases hx with
  | actual S _ => exact automatic_additive S

variable (S : Set ClassicalGroup)

def support : LocalData where
  characters := fun G _ ↦ {X | TestSpaces S G X}

theorem support_characters (h : R ∈ S) :
    characters R ∈ (support S).characters R.G := TestSpaces.actual R h

theorem support_iff :
    LocalAssumptions (support S) ↔ ∀ R ∈ S, (characters R).Independent := by
  constructor
  · intro a R h
    exact a.characterIndependent _ (support_characters S h)
  intro h
  have a : LocalAssumptions {} := by constructor <;> simp
  refine {a with characterIndependent := ?_, characterAdditive := ?_}
  · intro G _ X hX
    cases hX with
    | actual R hR => exact h R hR
  intro G _ X hX
  cases hX with
  | actual R _ => exact automatic_additive R

theorem only_independence (hi : (characters P.R).Independent) (m : LiftMultiplicity P.R)
    (h : SiegelLength.Bounds P)
    (t : ∀ hc : P.s = .Cstar, LowerFamily.Tests P hc) : P.Rallis := by
  have : LocalAssumptions (support {P.R}) :=
    (support_iff _).mpr (by rintro R hr; obtain rfl : R = P.R := hr; exact hi)
  exact comparison P m (support_characters (R := P.R) {P.R} rfl) h t

theorem from_independence (hi : (characters P.R).Independent)
    (h : SiegelLength.Bounds P) : P.Rallis :=
  only_independence P hi (ambient_multiplicity P.R) h (lower_tests P)

theorem star_independent (hi : (characters P.R).Independent) (hc : P.s = .Cstar) :
    ClosedSum P.factors := by
  have : LocalAssumptions (support {P.R}) :=
    (support_iff _).mpr (by rintro R hr; obtain rfl : R = P.R := hr; exact hi)
  exact upper_star P (support_characters (R := P.R) {P.R} rfl) hc

end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
