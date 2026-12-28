import CombUnipotent.Theory.GoodIntegralActualGoodResult
import CombUnipotent.Theory.GoodIntegralActualGoodScope

/-! # Integral estimates and classification at one parameter -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Actual.GoodRows
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower GoodCoinvariant GoodParameter GoodDifferential GoodOscillator
open Directional WavefrontRow
open scoped Classical ComplexConjugate
attribute [local instance] SiegelRegistered.assumptions

variable {D : LocalData} {M : Models} (b : Catalog D M)

variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v)) (c : CycleDataAt b t h)
    (k : Parameter) [z : LocalAssumptions (combinedList b t h c)]

/-- A good parameter on the specified catalog and all the integral
conclusions at this parameter. -/
def ConclusionAt : Prop :=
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
    e.Measured b t h F ∧ ResultAt b t h F e k

theorem conclusion_at
    (p : let _ := combined_core b t h c z
         (forms b).Wall (registered b) k) :
    ConclusionAt b t h c k := by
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
  exact ⟨u,l,a,g,specialize b t h F e k y p⟩

end BMSZ.Theory.GoodIntegral.Actual.GoodRows
