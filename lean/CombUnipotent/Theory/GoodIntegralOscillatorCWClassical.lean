import CombUnipotent.Theory.GoodIntegralOscillatorCWOrdinary

/-! # Ordinary ambient character registrations suffice for closed images -/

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
open WavefrontRow.Incidence.Germs.Column
variable {φ ψ : R.G → ℂ}

abbrev Distributions (D : LocalData) := ∀ R ∈ D.principalGroups, Distribution R

variable (D : LocalData) (χ : Distributions D)

inductive FullSpaces :
    (G : Type) → [Group G] → CharacterSpace G → Prop
  | actual (R : ClassicalGroup) (r : R ∈ D.principalGroups) :
      FullSpaces R.G (classical (χ R r)).space

def fullList : LocalData :=
  { replace D with
    characters := fun G _ ↦ D.characters G ∪ {X | FullSpaces D χ G X}
    regularModels := D.regularModels ∪
      {Q | ∃ (R : ClassicalGroup) (h : R ∈ D.principalGroups) (A : Theory.Action R.G),
        Object R A ∧ model (χ R h) A = Q} }

variable (a : LocalAssumptions (fullList D χ))
include a

theorem valid_full (R : ClassicalGroup) (r : R ∈ D.principalGroups)
    (A : Theory.Action R.G) (h : Object R A) : (model (χ R r) A).Valid :=
  a.regularTrace _ (.inr ⟨R,r,A,h,rfl⟩)

theorem full_independent {G : Type} [Group G] (X : CharacterSpace G)
    (h : X ∈ (replace D).characters G) : X.Independent := by
  rcases h with h|h
  · exact a.characterIndependent X (.inl h)
  cases h with
  | actual R r =>
    have m : LiftMultiplicity R :=
      rank_of_closure fun P hp ↦ a.howeClosure _ (.inr ⟨R,r,hp⟩)
    exact independent (χ R r) (valid_full D χ a R r) m
      (a.characterIndependent _ (.inr (.actual R r)))

theorem full_additive {G : Type} [Group G] (X : CharacterSpace G)
    (h : X ∈ (replace D).characters G) : X.Additive := by
  rcases h with h|h
  · exact a.characterAdditive X (.inl h)
  cases h with
  | actual R r =>
    exact additive (χ R r) (valid_full D χ a R r)
      (a.characterAdditive _ (.inr (.actual R r)))

theorem full_restrict : LocalAssumptions (replace D) :=
  { a with
    regularTrace := fun Q h ↦ a.regularTrace Q (.inl h)
    characterIndependent := full_independent D χ a
    characterAdditive := full_additive D χ a }

theorem full_restore : LocalAssumptions D := restore D (full_restrict D χ a)

end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
