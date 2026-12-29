import CombUnipotent.Theory.GoodIntegralActualSingle
import CombUnipotent.Theory.WavefrontGermLocal
import CombUnipotent.Theory.WavefrontGermActual

/-! # The local character input on the flags chosen from the oscillator -/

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
variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))

theorem realized_germ [LocalAssumptions (core D)] (F : Choices (forms b).stages)
    (c : CharacterCycles b hAtlas t h F) (w : TestSystems b hAtlas t h F)
    (i : Available b hAtlas t h F) (f : GoodAt b hAtlas t h F i) :
    Realized (germAt b hAtlas t h F c w i f) := by
  have r := ranges (F i.val).u (F i.val).problem.setup
  exact ⟨r.1, middle_dimension (F i.val).u (F i.val).problem.setup,
    r.2, fun j ↦ ⟨j,rfl⟩⟩

/-- Test functions and Haar measures for the actual sections.
They can be specified before asking for any character identity. -/
abbrev TestsAt :=
  ∀ [LocalAssumptions (core D)],
    TestSystems b hAtlas t h (actualChoices b)

variable (c : CycleDataAt b hAtlas t h) (w : TestsAt b hAtlas t h)

def germEntries : Set ScopedCharacter :=
  {R | ∃ (a : LocalAssumptions (core D)),
    letI := a
    R ∈ germSet b hAtlas t h (actualChoices b) c w}

theorem entries_eq [a : LocalAssumptions (core D)] :
    germEntries b hAtlas t h c w = germSet b hAtlas t h (actualChoices b) c w := by
  ext R
  exact ⟨fun ⟨_,r⟩ ↦ r,fun r ↦ ⟨a,r⟩⟩

theorem covered : Covers (combinedList b hAtlas t h c) (germEntries b hAtlas t h c w) := by
  rintro _ ⟨a,i,f,rfl⟩
  let _ := a
  exact ⟨germAt b hAtlas t h (actualChoices b) c w i f,
    ⟨a,i,f,rfl⟩,rfl,realized_germ b hAtlas t h (actualChoices b) c w i f⟩

/-- The ordinary expansions and normalized trace formula replace the
induced top cycle formula. The other domains are unchanged. -/
def hcList : LocalData :=
  withGerms (combinedList b hAtlas t h c) (germEntries b hAtlas t h c w)

theorem hc_recover (z : LocalAssumptions (hcList b hAtlas t h c w)) :
    LocalAssumptions (combinedList b hAtlas t h c) :=
  restore _ _ z (covered b hAtlas t h c w)

theorem hc_iff :
    LocalAssumptions (hcList b hAtlas t h c w) ↔
    LocalAssumptions (noTop (combinedList b hAtlas t h c)) ∧
      ∀ R ∈ germEntries b hAtlas t h c w, R.Ordinary ∧ R.p.Formula :=
  separate_iff _ _

theorem theorem_2_1_HC [a : LocalAssumptions (hcList b hAtlas t h c w)] :
    let z := hc_recover b hAtlas t h c w a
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
  let _ := hc_recover b hAtlas t h c w a
  exact theorem_2_1_local b hAtlas t h c

end BMSZ.Theory.GoodIntegral.Actual
