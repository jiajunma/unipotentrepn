import CombUnipotent.Theory.GoodIntegralOscillatorCWActual

/-! # Ordinary character inputs for the one-flag Siegel comparison -/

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

def withTests (D : LocalData) (R : ClassicalGroup) : LocalData :=
  { D with characters := fun G _ ↦ D.characters G ∪ {X | TestSpaces {R} G X} }

theorem from_classical (χ : Distribution R) (p : pairs R ⊆ D.howePairs)
    (j : (classical χ).space ∈ D.characters R.G)
    (g : ∀ A, Object R A → model χ A ∈ D.regularModels) : LocalAssumptions (withTests D R) := by
  have t (A) (a : Object R A) : (model χ A).Valid :=
    LocalAssumptions.regularTrace _ (g A a)
  have m : LiftMultiplicity R :=
    rank_of_closure fun Q hQ ↦ LocalAssumptions.howeClosure Q (p hQ)
  refine { (inferInstance : LocalAssumptions D) with
    characterIndependent := ?_
    characterAdditive := ?_ }
  · intro G _ X hx
    rcases hx with hx|hx
    · exact LocalAssumptions.characterIndependent _ hx
    cases hx with
    | actual S hS =>
      obtain rfl : S = R := hS
      exact independent χ t m (LocalAssumptions.characterIndependent _ j)
  intro G _ X hx
  rcases hx with hx|hx
  · exact LocalAssumptions.characterAdditive _ hx
  cases hx with
  | actual S hS =>
    obtain rfl : S = R := hS
    exact additive χ t (LocalAssumptions.characterAdditive _ j)

theorem ordinary_rallis (χ : Distribution P.R) (p : pairs P.R ⊆ D.howePairs)
    (j : (classical χ).space ∈ D.characters P.R.G)
    (g : ∀ A, Object P.R A → model χ A ∈ D.regularModels)
    (h : SiegelLength.Bounds P)
    (tests : ∀ hc : P.s = .Cstar, LowerFamily.Tests P hc) : P.Rallis := by
  have := from_classical χ p j g
  exact rallis P (D := withTests D P.R) p (.inr (.actual P.R rfl)) h tests

end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
