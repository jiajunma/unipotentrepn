import CombUnipotent.Theory.GoodIntegralActualTraces
import CombUnipotent.Theory.WavefrontColumnList

/-! # Local character inputs for the actual flags via compact finite approximations -/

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

open WavefrontRow.Incidence.Germs
open WavefrontRow.Incidence.Germs.Column
variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))

/-- A choice of test spaces. The second field concerns smoothness and
membership of compact averages, independently of all trace identities. -/
structure CharacterTests where
  tests : TestsAt b hAtlas t h
  averages : ∀ [LocalAssumptions (core b)],
    testConvention b hAtlas t h (actualChoices b) tests

variable (c : CycleDataAt b hAtlas t h) (w : CharacterTests b hAtlas t h)

def charactersAt : Set CharacterModel :=
  {Q | ∃ (a : LocalAssumptions (core b)),
    letI := a
    Q ∈ characterSet b hAtlas t h (actualChoices b) w.tests}

theorem charactersAt_eq [a : LocalAssumptions (core b)] :
    charactersAt b hAtlas t h w = characterSet b hAtlas t h (actualChoices b) w.tests := by
  ext R
  exact ⟨fun ⟨_,r⟩ ↦ r,fun r ↦ ⟨a,r⟩⟩

/-- The very same single-group character problems, now with their actual group topologies. -/
theorem forget_characters [LocalAssumptions (core b)] :
    CharacterModel.toNuclearModel '' charactersAt b hAtlas t h w = tracesAt b hAtlas t h w.tests := by
  rw [charactersAt_eq,tracesAt_eq,character_image]

/-- Add just the ordinary expansions and the single-group HC character rules. -/
def regularList : LocalData :=
  let E := noTop (combinedList b hAtlas t h c)
  { E with
    germs := E.germs ∪ germEntries b hAtlas t h c w.tests
    regularModels := E.regularModels ∪ charactersAt b hAtlas t h w }

theorem regular_iff :
    LocalAssumptions (regularList b hAtlas t h c w) ↔
    LocalAssumptions (noTop (combinedList b hAtlas t h c)) ∧
      (∀ R ∈ germEntries b hAtlas t h c w.tests, R.Ordinary) ∧
      (∀ Q ∈ charactersAt b hAtlas t h w, Q.Valid) := by
  constructor
  · intro a
    exact ⟨{a with
      asymptotics := fun R r ↦ a.asymptotics R (.inl r)
      regularTrace := fun Q q ↦ a.regularTrace Q (.inl q)},
      fun R r ↦ a.asymptotics R (.inr r),fun Q q ↦ a.regularTrace Q (.inr q)⟩
  rintro ⟨a,g,v⟩
  exact {a with
    asymptotics := fun R r ↦ Or.elim r (a.asymptotics R) (g R)
    regularTrace := fun Q q ↦ Or.elim q (a.regularTrace Q) (v Q)}

theorem regular_to_hc (z : LocalAssumptions (regularList b hAtlas t h c w)) :
    LocalAssumptions (hcList b hAtlas t h c w.tests) := by
  obtain ⟨a,g,v⟩ := (regular_iff b hAtlas t h c w).mp z
  refine (hc_iff b hAtlas t h c w.tests).mpr ⟨a,fun R r ↦ ⟨g R r,?_⟩⟩
  obtain ⟨j,r⟩ := r
  let _ := j
  exact formula_of_regular b hAtlas t h (actualChoices b) w.tests w.averages
    (fun Q hQ ↦ v Q ⟨j,hQ⟩) c R r

theorem regular_recover (z : LocalAssumptions (regularList b hAtlas t h c w)) :
    LocalAssumptions (combinedList b hAtlas t h c) :=
  hc_recover b hAtlas t h c w.tests (regular_to_hc b hAtlas t h c w z)

theorem theorem_2_1_regular [a : LocalAssumptions (regularList b hAtlas t h c w)] :
    let z := regular_recover b hAtlas t h c w a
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
  let _ := regular_recover b hAtlas t h c w a
  exact theorem_2_1_local b hAtlas t h c

end BMSZ.Theory.GoodIntegral.Actual
