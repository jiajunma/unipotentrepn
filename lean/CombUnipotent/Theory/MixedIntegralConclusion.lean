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

variable {D : LocalData} {M : Models} (b : Catalog D M)

open MixedParameter (Key)

variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v)) (c : CycleDataAt b t h)
    [z : LocalAssumptions (combinedList b t h c)]

/-- The analytic comparison is made before selecting a mixed parameter.
For a compatible flag this specializes to the actual induced metric. -/
def Conclusion : Prop :=
    let _ := combined_core b t h c z
    let _ := combined_tests b t h c z
    let r := selected_lists b t h c
    let _ := without_factors b t h c r
    let _ := at_series b t h c r
    let _ := at_characters b t h c r
    let F := actualChoices b
    let _ := by_groups b t h
    let e := Assembly.of_all_characters b t h F (endpoint_group b) (on_families b t h c)
    UpperHaar b ∧ (∀ i, LowerHaar (F i).problem) ∧ (∀ i, (F i).problem.Rallis) ∧
    e.Measured b t h F ∧
    ∀ (k : Key) (d : Input (e.fixed b t h F).siegel k), ResultAt b t h F e k d

theorem theorem_2_1_mixed : Conclusion b t h c (z := z) := by
  let _ := combined_core b t h c z
  let _ := combined_tests b t h c z
  let r := selected_lists b t h c
  let _ := without_factors b t h c r
  let _ := at_series b t h c r
  let _ := at_characters b t h c r
  let F := actualChoices b
  let _ := by_groups b t h
  let e := Assembly.of_all_characters b t h F (endpoint_group b) (on_families b t h c)
  obtain ⟨u,l,a,g,y⟩ := theorem_2_1_local b t h c
  exact ⟨u,l,a,g,fun k ↦ specialize b t h F e k y⟩

end BMSZ.Theory.GoodIntegral.Actual.MixedRows
