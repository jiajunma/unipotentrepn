import CombUnipotent.Theory.GoodIntegralActualAvailable

/-! # The smallest lists containing the chosen support and character problems -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Actual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower GoodCoinvariant GoodParameter GoodDifferential GoodOscillator
open Directional WavefrontRow
open scoped Classical ComplexConjugate

variable {D : LocalData} {M : Models} (b : Catalog D M) (hAtlas : OscillatorChoice.SmoothAtlas b)

variable [LocalAssumptions (core b)]
  (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
  (F : Choices (forms b).stages)
  (f : FrameChoices b hAtlas t h F) (c : CharacterCycles b hAtlas t h F)

variable (z : Available b hAtlas t h F) (g : MatrixAt b hAtlas t h F z)

/-- The matrix statement supplies one good filtration per natural
character. Its proof is used for finite generation, independently
of the character theorem on the assembled family. -/
def familyAt :=
  InducedFamily.of_matrix (base b hAtlas t h F z.val).Z (F z.val).u
    (actions b hAtlas t h F z) g (c.source z) (c.target z)

def parabolicAt :=
  (familyAt b hAtlas t h F c z g).parabolic (base b hAtlas t h F z.val).Z (F z.val).u
    (prior_reading (k := (F z.val).k) (base b hAtlas t h F z.val)
      ((forms b).covers z.val.p.tail) z.prop.choose_spec ((forms b).cycles z.val.p.tail))

/-- Only two lists are populated. A row without a preceding history
introduces neither a frame nor a character problem. No theorem about the
selected lists is invoked to define them. -/
def selected : LocalData where
  inductionFrames S := {r | ∃ (z : Available b hAtlas t h F) (j : NaturalAt b hAtlas t h F z),
    f.label z j = (⟨S,r⟩ : FrameLabel)}
  parabolics := {J | ∃ (z : Available b hAtlas t h F) (g : MatrixAt b hAtlas t h F z),
    parabolicAt b hAtlas t h F c z g = J}

theorem selected_frame (j : NaturalAt b hAtlas t h F z) :
    (f.label z j).2 ∈ (selected b hAtlas t h F f c).inductionFrames (f.label z j).1 :=
  ⟨z,j,rfl⟩

theorem selected_character :
    parabolicAt b hAtlas t h F c z g ∈ (selected b hAtlas t h F f c).parabolics :=
  ⟨z,g,rfl⟩

/-- Each of these sets is contained in every list that covers the
same chosen data. Neither the labels nor the actions are enlarged. -/
theorem selected_le (E : LocalData)
    (a : ∀ (z : Available b hAtlas t h F) (j : NaturalAt b hAtlas t h F z),
      (f.label z j).2 ∈ E.inductionFrames (f.label z j).1)
    (p : ∀ (z : Available b hAtlas t h F) (g : MatrixAt b hAtlas t h F z),
      parabolicAt b hAtlas t h F c z g ∈ E.parabolics) :
    (∀ S, (selected b hAtlas t h F f c).inductionFrames S ⊆ E.inductionFrames S) ∧
      (selected b hAtlas t h F f c).parabolics ⊆ E.parabolics := by
  constructor
  · rintro S r ⟨y,j,hj⟩
    have hh := a y j
    rw [hj] at hh
    exact hh
  · rintro J ⟨y,w,rfl⟩
    exact p y w

end BMSZ.Theory.GoodIntegral.Actual
