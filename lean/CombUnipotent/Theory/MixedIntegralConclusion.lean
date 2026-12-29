import CombUnipotent.Theory.MixedIntegralAt

/-! # The mixed parameter theorem from the assembled analytic hypotheses -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Actual.MixedRows
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower GoodCoinvariant GoodParameter GoodDifferential GoodOscillator
open Directional WavefrontRow
open scoped Classical ComplexConjugate
attribute [local instance] SiegelRegistered.assumptions

variable {D : LocalData} {M : Models} (b : Catalog D M) (hAtlas : OscillatorChoice.SmoothAtlas b)

open MixedParameter (Key)

variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v)) (c : CycleDataAt b hAtlas t h)
    [z : LocalAssumptions (combinedList b hAtlas t h c)]

/-- The analytic comparison is made before selecting a mixed parameter.
For a compatible flag this specializes to the actual induced metric. -/
def Conclusion : Prop :=
    let _ := combined_core b hAtlas t h c z
    let r := selected_lists b hAtlas t h c
    let _ := without_factors b hAtlas t h c r
    let _ := at_series b hAtlas t h c r
    let _ := at_characters b hAtlas t h c r
    let F := actualChoices b
    let _ := by_groups b hAtlas t h
    let e := Assembly.of_all_characters b hAtlas t h F (endpoint_group b) (on_families b hAtlas t h c)
    UpperHaar b ∧ (∀ i, LowerHaar (F i).problem) ∧ (∀ i, (F i).problem.Rallis) ∧
    e.Measured b hAtlas t h F ∧
    ∀ (k : Key) (d : Input (e.fixed b hAtlas t h F).siegel k), ResultAt b hAtlas t h F e k d

theorem theorem_2_1_mixed : Conclusion b hAtlas t h c (z := z) := by
  let _ := combined_core b hAtlas t h c z
  let r := selected_lists b hAtlas t h c
  let _ := without_factors b hAtlas t h c r
  let _ := at_series b hAtlas t h c r
  let _ := at_characters b hAtlas t h c r
  let F := actualChoices b
  let _ := by_groups b hAtlas t h
  let e := Assembly.of_all_characters b hAtlas t h F (endpoint_group b) (on_families b hAtlas t h c)
  obtain ⟨u,l,a,g,y⟩ := theorem_2_1_local b hAtlas t h c
  exact ⟨u,l,a,g,fun k ↦ specialize b hAtlas t h F e k y⟩

end BMSZ.Theory.GoodIntegral.Actual.MixedRows
