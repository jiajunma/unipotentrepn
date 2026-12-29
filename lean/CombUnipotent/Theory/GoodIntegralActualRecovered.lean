import CombUnipotent.Theory.GoodIntegralActualGenerated
import CombUnipotent.Theory.GoodIntegralFamilyChosenFrame

/-! # Choosing the support labels within an existing list -/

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

variable [LocalAssumptions (core D)]
  (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
  (F : Choices (forms b).stages)

/-- A collection of support models for the required characters
determines a choice of frames among the original registrations.
No local character theorem enters the selection. -/
theorem choose_frames (s : ∀ i, SupportSources (base b hAtlas t h F i) (F i).u) :
    ∃ f : FrameChoices b hAtlas t h F,
      ∀ (z : Available b hAtlas t h F) (j : NaturalAt b hAtlas t h F z),
        (f.label z j).2 ∈ D.inductionFrames (f.label z j).1 := by
  have p (z : Available b hAtlas t h F) (j : NaturalAt b hAtlas t h F z) :
      ∃ q : FrameLabel, FrameOn (onlyFrame q) (F z.val).u.split.flag
        (supportShape b hAtlas t h F z) (actions b hAtlas t h F z j) ∧ q.2 ∈ D.inductionFrames q.1 := by
    have r := (s z.val).frame_at (base b hAtlas t h F z.val) (F z.val).u
      (fun p ↦ (forms b).covers p) z.prop j
    exact r.select
  choose f g v using p
  exact ⟨⟨f,g⟩,v⟩

theorem frames_iff :
    (∀ i, SupportSources (base b hAtlas t h F i) (F i).u) ↔
      ∃ f : FrameChoices b hAtlas t h F, ∀ (z : Available b hAtlas t h F) (j : NaturalAt b hAtlas t h F z),
        (f.label z j).2 ∈ D.inductionFrames (f.label z j).1 := by
  refine ⟨choose_frames b hAtlas t h F,?_⟩
  rintro ⟨f,r⟩ i
  apply SupportSources.on_chosen
  intro g j
  let z : Available b hAtlas t h F := ⟨i,g⟩
  exact (f.realizes z j).use_selected (D := SiegelRegistered.reduced (scope b hAtlas t h F)) (r z j)

end BMSZ.Theory.GoodIntegral.Actual
