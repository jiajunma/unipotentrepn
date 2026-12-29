import CombUnipotent.Theory.GoodIntegralActualRegistryEquiv

/-! # The integral statement with a single local assumption -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Actual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower GoodCoinvariant GoodParameter GoodDifferential GoodOscillator
open Directional WavefrontRow
open scoped Classical ComplexConjugate
attribute [local instance] SiegelRegistered.assumptions

variable {D : LocalData} {M : Models} (b : Catalog D M) (hAtlas : OscillatorChoice.SmoothAtlas b)

variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v)) (c : CycleDataAt b hAtlas t h)

theorem results_on_flags [LocalAssumptions (core b)]
    (r : LocalAssumptions (onFlags b hAtlas t h c)) :
    let _ := without_factors b hAtlas t h c r
    let _ := at_series b hAtlas t h c r
    let _ := at_characters b hAtlas t h c r
    let F := actualChoices b
    let _ := by_groups b hAtlas t h
    let e := Assembly.of_all_characters b hAtlas t h F (endpoint_group b) (on_families b hAtlas t h c)
    UpperHaar b ∧ (∀ i, LowerHaar (F i).problem) ∧ (∀ i, (F i).problem.Rallis) ∧
    e.Measured b hAtlas t h F ∧ e.Conclusion b hAtlas t h F := by
  let _ := without_factors b hAtlas t h c r
  let _ := at_series b hAtlas t h c r
  let _ := at_characters b hAtlas t h c r
  exact theorem_2_1_integrals b hAtlas t h c

variable [z : LocalAssumptions (combinedList b hAtlas t h c)]

theorem selected_lists :
    let _ := combined_core b hAtlas t h c z
    LocalAssumptions (onFlags b hAtlas t h c) := by
  let _ := combined_core b hAtlas t h c z
  exact (combined_eq b hAtlas t h c ▸ z : LocalAssumptions (onFlags b hAtlas t h c))

/-- The sole external instance is indexed before one invokes any of its fields. -/
theorem theorem_2_1_local :
    let _ := combined_core b hAtlas t h c z
    let r := selected_lists b hAtlas t h c
    let _ := without_factors b hAtlas t h c r
    let _ := at_series b hAtlas t h c r
    let _ := at_characters b hAtlas t h c r
    let F := actualChoices b
    let _ := by_groups b hAtlas t h
    let e := Assembly.of_all_characters b hAtlas t h F (endpoint_group b) (on_families b hAtlas t h c)
    UpperHaar b ∧ (∀ i, LowerHaar (F i).problem) ∧ (∀ i, (F i).problem.Rallis) ∧
    e.Measured b hAtlas t h F ∧ e.Conclusion b hAtlas t h F := by
  let _ := combined_core b hAtlas t h c z
  exact results_on_flags b hAtlas t h c (selected_lists b hAtlas t h c)

end BMSZ.Theory.GoodIntegral.Actual
