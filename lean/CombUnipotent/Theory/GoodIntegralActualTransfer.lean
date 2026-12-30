import CombUnipotent.Theory.GoodIntegralActualCombine

/-! # Simultaneous induction and classification with just the selected geometric tests -/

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

open SiegelRegistered (trim endpoint)
open SiegelCriterion (empty)
variable [LocalAssumptions (core D)]
  (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
  (F : Choices (forms b).stages)
  (f : FrameChoices b hAtlas t h F) (c : CharacterCycles b hAtlas t h F)

omit [LocalAssumptions (core D)] in
theorem support_domains :
    (combined b hAtlas t h F f c).inductionFrames =
      (fun S ↦ D.inductionFrames S ∪ (selected b hAtlas t h F f c).inductionFrames S) ∧
    (combined b hAtlas t h F f c).parabolics =
      D.parabolics ∪ (selected b hAtlas t h F f c).parabolics := ⟨rfl,rfl⟩

variable [LocalAssumptions (combined b hAtlas t h F f c)]

/-- The target cycle value is a conclusion. Only the geometric
frames of the available histories are added to the lists. -/
theorem Criteria.on_selected (a : Criteria F) :
    let _ := for_scope b hAtlas t h F f c
    let _ := for_geometry b hAtlas t h F f c
    let _ := a.assumptions b hAtlas t h F
    Result b hAtlas t h F (Comparisons.of_selected b hAtlas t h F f c (a.compact b F)) := by
  let _ := for_scope b hAtlas t h F f c
  let _ := for_geometry b hAtlas t h F f c
  let _ := a.assumptions b hAtlas t h F
  exact result b hAtlas t h F _

end BMSZ.Theory.GoodIntegral.Actual
