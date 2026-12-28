import CombUnipotent.Theory.GoodIntegralOscillatorCWImageLength

/-! # Replacing closed ranges by the ordinary character and Howe inputs -/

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

/-- The characters and groups remain paired without a choice of
isomorphic group coordinates. -/
inductive TestSpaces (S : Set ClassicalGroup) :
    (G : Type) → [Group G] → CharacterSpace G → Prop
  | actual (R : ClassicalGroup) (r : R ∈ S) : TestSpaces S R.G (characters R)

/-- Only ordinary dual pairs, smooth categories, and distribution
characters are added at the ambient groups. -/
def replace (D : LocalData) : LocalData :=
  { D with
    principalGroups := ∅
    howePairs := D.howePairs ∪ {P | ∃ R ∈ D.principalGroups, P ∈ pairs R}
    smoothCategories := D.smoothCategories ∪ category '' D.principalGroups
    characters := fun G _ ↦ D.characters G ∪ {X | TestSpaces D.principalGroups G X} }

theorem closed (D : LocalData) (a : LocalAssumptions (replace D))
    (R : ClassicalGroup) (h : R ∈ D.principalGroups) : ClosedAt R :=
  registered (D := replace D) (fun _ hp ↦ .inr ⟨R,h,hp⟩)
    (.inr ⟨R,h,rfl⟩) (.inr (.actual R h))

theorem restore (D : LocalData) (a : LocalAssumptions (replace D)) : LocalAssumptions D :=
  { a with
    howeBilinear := fun _ h ↦ a.howeBilinear _ (.inl h)
    howeClosure := fun _ h ↦ a.howeClosure _ (.inl h)
    smoothFinite := fun _ h ↦ a.smoothFinite _ (.inl h)
    characterIndependent := fun _ h ↦ a.characterIndependent _ (.inl h)
    characterAdditive := fun _ h ↦ a.characterAdditive _ (.inl h)
    closedRange := closed D a }

theorem no_closed (D : LocalData) : (replace D).principalGroups = ∅ := rfl

end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
