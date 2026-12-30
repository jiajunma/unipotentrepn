import CombUnipotent.Theory.GoodIntegralActualResult

/-! # The full conclusion without any external Siegel decomposition -/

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

omit [LocalAssumptions (core D)] in
theorem Criteria.rallis (a : Criteria F) (i : Index (forms b).stages) : (F i).problem.Rallis := by
  have hi := a i
  split at hi
  · exact SiegelRegistered.verified.rallis ⟨‹_›,.inl hi⟩
  exact hi.rallis

attribute [local instance] SiegelRegistered.assumptions

omit [LocalAssumptions (core D)] in
/-- The *only* two lists on which classical theorems are invoked in
this statement both have empty Siegel entries. -/
theorem empty_lists :
    (core D).siegel = ∅ ∧ (empty (scope b hAtlas t h F)).siegel = ∅ := ⟨rfl,rfl⟩

variable [LocalAssumptions (empty (scope b hAtlas t h F))]

theorem Criteria.main (a : Criteria F)
    (g : ∀ i, InducedInputs (base b hAtlas t h F i) (F i).u) :
    let _ := a.assumptions b hAtlas t h F
    Result b hAtlas t h F (a.comparisons b hAtlas t h F g) := by
  let _ := a.assumptions b hAtlas t h F
  exact result b hAtlas t h F _

end BMSZ.Theory.GoodIntegral.Actual
