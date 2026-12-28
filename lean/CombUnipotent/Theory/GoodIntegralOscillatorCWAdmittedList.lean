import CombUnipotent.Theory.GoodIntegralOscillatorCWAdmittedSupport


/-! # Ambient independence using only admissible simple characters -/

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

namespace Ordinary

/-- The character conditions on a single doubled group. -/
def OnGroup (R : ClassicalGroup) : Prop :=
  (characters R).Independent ∧ (characters R).Additive

/-- The doubled groups require only character spaces. The Howe
pairs lie on the original list of upper and lower covers. -/
def onAmbients (D : LocalData) : LocalData :=
  { D with characters := fun G _ ↦ D.characters G ∪ {X | TestSpaces D.principalGroups G X} }

theorem onAmbients_iff (D : LocalData) :
    LocalAssumptions (onAmbients D) ↔
      LocalAssumptions D ∧ ∀ R ∈ D.principalGroups, OnGroup R := by
  constructor
  · intro a
    refine ⟨{ a with
      characterIndependent := fun _ h ↦ a.characterIndependent _ (.inl h)
      characterAdditive := fun _ h ↦ a.characterAdditive _ (.inl h) },?_⟩
    intro R r
    exact ⟨a.characterIndependent _ (.inr (.actual R r)),a.characterAdditive _ (.inr (.actual R r))⟩
  rintro ⟨a,h⟩
  refine {a with characterIndependent := ?_, characterAdditive := ?_}
  · rintro G i X (p | p)
    · exact a.characterIndependent X p
    · cases p with | actual R r => exact (h R r).1
  rintro G i X (p | p)
  · exact a.characterAdditive X p
  cases p with | actual R r => exact (h R r).2

abbrev Distributions (D : LocalData) := ∀ R ∈ D.principalGroups, Distribution R

variable (D : LocalData) (χ : Distributions D)

inductive FullSpaces :
    (G : Type) → [Group G] → CharacterSpace G → Prop
  | actual (R : ClassicalGroup) (r : R ∈ D.principalGroups) :
      FullSpaces R.G (classical (χ R r)).space

def fullList : LocalData :=
  { onAmbients D with
    principalGroups := ∅
    characters := fun G _ ↦ D.characters G ∪ {X | FullSpaces D χ G X}
    regularModels := D.regularModels ∪
      {Q | ∃ (R : ClassicalGroup) (h : R ∈ D.principalGroups) (A : Theory.Action R.G),
        Admitted R A ∧ A.Simple ∧ model (classical (χ R h)) A = Q} }

variable (a : LocalAssumptions (fullList D χ))
include a

theorem valid_full (R : ClassicalGroup) (r : R ∈ D.principalGroups)
    (A : Theory.Action R.G) (h : Admitted R A) (hs : A.Simple) :
    (model (classical (χ R r)) A).Valid :=
  a.regularTrace _ (.inr ⟨R,r,A,h,hs,rfl⟩)

theorem full_independent {G : Type} [Group G] (X : CharacterSpace G)
    (h : X ∈ (onAmbients D).characters G) : X.Independent := by
  rcases h with h|h
  · exact a.characterIndependent X (.inl h)
  cases h with
  | actual R r =>
    exact independent (χ R r) (valid_full D χ a R r)
      (a.characterIndependent _ (.inr (.actual R r)))

theorem full_additive {G : Type} [Group G] (X : CharacterSpace G)
    (h : X ∈ (onAmbients D).characters G) : X.Additive := by
  rcases h with h|h
  · exact a.characterAdditive X (.inl h)
  cases h with
  | actual R r =>
    exact automatic_additive R

theorem full_restrict : LocalAssumptions (onAmbients D) :=
  { a with
    regularTrace := fun Q h ↦ a.regularTrace Q (.inl h)
    characterIndependent := full_independent D χ a
    characterAdditive := full_additive D χ a }

theorem full_restore : LocalAssumptions D :=
  ((onAmbients_iff D).mp (full_restrict D χ a)).1

end Ordinary
end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
