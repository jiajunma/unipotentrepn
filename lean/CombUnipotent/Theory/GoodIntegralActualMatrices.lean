import CombUnipotent.Theory.GoodIntegralActualSelected

/-! # Obtaining the matrix estimates before the character comparison -/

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

variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
  (F : Choices (forms b).stages)
  (f : FrameChoices b hAtlas t h F) (c : CharacterCycles b hAtlas t h F)

variable (z : Available b hAtlas t h F)

/-- This calculation only needs the frame list. It can be done in
any scope containing the selected frames, without any character data. -/
theorem matrix_of_list {E : LocalData} [hInducedSupport : Fact (LocalData.InducedSupportOn E)]
    (p : ∀ j, (f.label z j).2 ∈ E.inductionFrames (f.label z j).1) :
    MatrixAt b hAtlas t h F z := by
  intro j
  have v := (f.realizes z j).use_selected (D := E) (p j)
  exact v.matrix (base b hAtlas t h F z.val).Z (F z.val).u

variable [hInducedSupport : Fact (LocalData.InducedSupportOn (selected b hAtlas t h F f c))]

include f c in
theorem selected_matrix : MatrixAt b hAtlas t h F z :=
  matrix_of_list b hAtlas t h F f z (E := selected b hAtlas t h F f c)
    (selected_frame b hAtlas t h F f c z)

/-- Once the support computation is carried out, proof irrelevance
leaves exactly one character problem per available row. -/
theorem selected_iff (J : ParabolicModel) :
    J ∈ (selected b hAtlas t h F f c).parabolics ↔ ∃ z : Available b hAtlas t h F,
      parabolicAt b hAtlas t h F c z (selected_matrix b hAtlas t h F f c z) = J := by
  constructor
  · rintro ⟨y,_,rfl⟩
    exact ⟨y,rfl⟩
  · rintro ⟨y,rfl⟩
    exact selected_character b hAtlas t h F f c y _

end BMSZ.Theory.GoodIntegral.Actual
