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

theorem only_independence (hi : (characters P.R).Independent) (m : LiftMultiplicity P.R)
    (h : SiegelLength.Bounds P)
    (t : ∀ hc : P.s = .Cstar, LowerFamily.Tests P hc) : P.Rallis := by
  have : LocalAssumptions {} := by constructor <;> simp
  have := attach {} hi
  exact comparison P (D := withTests {} P.R) m (.inr (.actual P.R rfl)) h t

theorem from_independence (p : pairs P.R ⊆ D.howePairs)
    (hi : (characters P.R).Independent) (h : SiegelLength.Bounds P) : P.Rallis := by
  have := attach D hi
  exact of_pairs P (D := withTests D P.R) p (.inr (.actual P.R rfl)) h

theorem star_independent (p : pairs P.R ⊆ D.howePairs)
    (hi : (characters P.R).Independent) (hc : P.s = .Cstar) : ClosedSum P.factors := by
  have := attach D hi
  exact upper_star P (D := withTests D P.R) p (.inr (.actual P.R rfl)) hc

end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
