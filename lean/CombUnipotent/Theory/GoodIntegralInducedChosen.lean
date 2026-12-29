import CombUnipotent.Theory.GoodIntegralInducedFrame
import CombUnipotent.Theory.GoodIntegralActualAvailable

/-! # Enveloping-algebra coordinates on the actual support frames -/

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

variable (z : Available b hAtlas t h F)

abbrev CenterAt {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
    {i : Cases s xs} (Z : Weak.Diagrams A U R s xs q i) :=
  Induced.Coordinates (Z.phase i).target

abbrev NativeCenter := CenterAt (base b hAtlas t h F z.val).Z

/-- A choice of Harish-Chandra coordinates once per ambient group.
The section representation and its differential have no input slot. -/
abbrev NativeCenters := ∀ z : Available b hAtlas t h F, NativeCenter b hAtlas t h F z

theorem weak_sections (j : NaturalAt b hAtlas t h F z) :
    WeakAction (S := (base b hAtlas t h F z.val).U) (actions b hAtlas t h F z j).τ :=
  (sectionAt_spec (base b hAtlas t h F z.val) (F z.val).u z.prop.choose_spec j).weak_action

variable (C : NativeCenters b hAtlas t h F)

def nativeFrames : FrameChoices b hAtlas t h F where
  label z j := Induced.label (base b hAtlas t h F z.val).Z (F z.val).u (C z)
    (actions b hAtlas t h F z j) (weak_sections b hAtlas t h F z j)
  realizes z j := Induced.realizes (base b hAtlas t h F z.val).Z (F z.val).u (C z)
    (actions b hAtlas t h F z j) (weak_sections b hAtlas t h F z j)

theorem native_support :
    (∀ j, ((nativeFrames b hAtlas t h F C).label z j).2.SupportInduction) ↔ MatrixAt b hAtlas t h F z := by
  exact Iff.rfl

end BMSZ.Theory.GoodIntegral.Actual
