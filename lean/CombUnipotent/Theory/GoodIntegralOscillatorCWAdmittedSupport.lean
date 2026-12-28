import CombUnipotent.Theory.GoodIntegralOscillatorCWAdmittedFamilies

/-! # Registration on doubled groups without any auxiliary dual pair -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup
open MeasureTheory hiding average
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

open WavefrontRow.Incidence.Germs.Column
namespace Ordinary

inductive TestSpaces (S : Set ClassicalGroup) :
    (G : Type) → [Group G] → CharacterSpace G → Prop
  | actual (R : ClassicalGroup) (r : R ∈ S) : TestSpaces S R.G (characters R)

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

theorem support_of_families {D : LocalData} [LocalAssumptions D]
    (h : ∀ R ∈ S, finiteFamilies D R) : LocalAssumptions (support S) :=
  (support_iff S).mpr fun R hR ↦ independent_of_families (h R hR)

theorem no_pairs : (support S).howePairs = ∅ := rfl

end Ordinary
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
