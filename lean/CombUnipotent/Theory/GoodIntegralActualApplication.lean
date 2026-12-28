import CombUnipotent.Theory.GoodIntegralActualAtParameter

/-! # Application of the Haar comparison at a given parameter -/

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

open GoodSiegel _root_.ACResult
open SiegelRegistered (trim reduced)
open MixedParameter (Key)

variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v)) (c : CycleDataAt b t h)
    [localProof : LocalAssumptions (combinedList b t h c)]
    {xs : DualPart} {s : Kind} {z : Signs} (q : DualOrbit xs (root s))

/-- Data for a single orbit and signature on the automatically selected flags. -/
abbrev AtOrbit (z : Signs) :=
    let _ := combined_core b t h c localProof
    let _ := combined_tests b t h c localProof
    let r := selected_lists b t h c
    let _ := without_factors b t h c r
    let _ := at_series b t h c r
    let _ := at_characters b t h c r
    let F := actualChoices b
    let _ := by_groups b t h
    let e := Assembly.of_all_characters b t h F (endpoint_group b) (on_families b t h c)
    ParameterData b t h F e q z

variable {q} (hz : Counting.Form xs s z) (a : AtOrbit b t h c q z)

/-- All the measured integral statements, the count, and the realization
on the original group. The parameter data occur as an explicit argument. -/
def Application : Prop :=
    let _ := combined_core b t h c localProof
    let _ := combined_tests b t h c localProof
    let r := selected_lists b t h c
    let _ := without_factors b t h c r
    let _ := at_series b t h c r
    let _ := at_characters b t h c r
    let F := actualChoices b
    let _ := by_groups b t h
    let e := Assembly.of_all_characters b t h F (endpoint_group b) (on_families b t h c)
    UpperHaar b ∧ (∀ i, LowerHaar (F i).problem) ∧ (∀ i, (F i).problem.Rallis) ∧
    e.Measured b t h F ∧ AtParameter b t h F e hz a

theorem theorem_2_1_at : Application b t h c hz a := by
  let _ := combined_core b t h c localProof
  let _ := combined_tests b t h c localProof
  let r := selected_lists b t h c
  let _ := without_factors b t h c r
  let _ := at_series b t h c r
  let _ := at_characters b t h c r
  let F := actualChoices b
  let _ := by_groups b t h
  let e := Assembly.of_all_characters b t h F (endpoint_group b) (on_families b t h c)
  obtain ⟨u,l,p,g,y⟩ := theorem_2_1_local b t h c
  exact ⟨u,l,p,g,at_parameter b t h F e hz a y⟩

end BMSZ.Theory.GoodIntegral.Actual
