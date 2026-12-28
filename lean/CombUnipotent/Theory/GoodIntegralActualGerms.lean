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

variable {D : LocalData} {M : Models} (b : Catalog D M)

open WavefrontRow.Incidence.Germs
variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))

theorem realized_germ [LocalAssumptions (core b)] (F : Choices (forms b).stages)
    (c : CharacterCycles b t h F) (w : TestSystems b t h F)
    (i : Available b t h F) (f : GoodAt b t h F i) :
    Realized (germAt b t h F c w i f) := by
  have r := ranges (F i.val).u (F i.val).problem.setup
  exact ⟨r.1, middle_dimension (F i.val).u (F i.val).problem.setup,
    r.2, fun j ↦ ⟨j,rfl⟩⟩

/-- Test functions and Haar measures for the actual sections.
They can be specified before asking for any character identity. -/
abbrev TestsAt :=
  ∀ [LocalAssumptions (core b)] [LocalAssumptions (testList b)],
    TestSystems b t h (actualChoices b)

variable (c : CycleDataAt b t h) (w : TestsAt b t h)

def germEntries : Set ScopedCharacter :=
  {R | ∃ (a : LocalAssumptions (core b)) (q : LocalAssumptions (@testList D M b a)),
    letI := a
    letI := q
    R ∈ germSet b t h (actualChoices b) c w}

theorem entries_eq [a : LocalAssumptions (core b)] [q : LocalAssumptions (testList b)] :
    germEntries b t h c w = germSet b t h (actualChoices b) c w := by
  ext R
  exact ⟨fun ⟨_,_,r⟩ ↦ r,fun r ↦ ⟨a,q,r⟩⟩

theorem covered : Covers (combinedList b t h c) (germEntries b t h c w) := by
  rintro _ ⟨a,q,i,f,rfl⟩
  let _ := a
  let _ := q
  exact ⟨germAt b t h (actualChoices b) c w i f,
    ⟨a,q,i,f,rfl⟩,rfl,realized_germ b t h (actualChoices b) c w i f⟩

/-- The ordinary expansions and normalized trace formula replace the
induced top cycle formula. The other domains are unchanged. -/
def hcList : LocalData :=
  withGerms (combinedList b t h c) (germEntries b t h c w)

theorem hc_recover (z : LocalAssumptions (hcList b t h c w)) :
    LocalAssumptions (combinedList b t h c) :=
  restore _ _ z (covered b t h c w)

theorem hc_iff :
    LocalAssumptions (hcList b t h c w) ↔
    LocalAssumptions (noTop (combinedList b t h c)) ∧
      ∀ R ∈ germEntries b t h c w, R.Ordinary ∧ R.p.Formula :=
  separate_iff _ _

theorem theorem_2_1_HC [a : LocalAssumptions (hcList b t h c w)] :
    let z := hc_recover b t h c w a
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
    e.Measured b t h F ∧ e.Conclusion b t h F := by
  let _ := hc_recover b t h c w a
  exact theorem_2_1_local b t h c

end BMSZ.Theory.GoodIntegral.Actual
