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

variable {D : LocalData} {M : Models} (b : Catalog D M) (hAtlas : OscillatorChoice.SmoothAtlas b)

open GoodSiegel _root_.ACResult
open SiegelRegistered (trim reduced)
open MixedParameter (Key)

variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v)) (c : CycleDataAt b hAtlas t h)
    [localProof : LocalAssumptions (combinedList b hAtlas t h c)]
    {xs : DualPart} {s : Kind} {z : Signs} (q : DualOrbit xs (root s))

/-- Data for a single orbit and signature on the automatically selected flags. -/
abbrev AtOrbit (z : Signs) :=
    let _ := combined_core b hAtlas t h c localProof
    let r := selected_lists b hAtlas t h c
    let _ := without_factors b hAtlas t h c r
    let _ := at_series b hAtlas t h c r
    let _ := at_characters b hAtlas t h c r
    let F := actualChoices b
    let _ := by_groups b hAtlas t h
    let e := Assembly.of_all_characters b hAtlas t h F (endpoint_group b) (on_families b hAtlas t h c)
    ParameterData b hAtlas t h F e q z

variable {q} (hz : Counting.Form xs s z) (a : AtOrbit b hAtlas t h c q z)

/-- All the measured integral statements, the count, and the realization
on the original group. The parameter data occur as an explicit argument. -/
def Application : Prop :=
    let _ := combined_core b hAtlas t h c localProof
    let r := selected_lists b hAtlas t h c
    let _ := without_factors b hAtlas t h c r
    let _ := at_series b hAtlas t h c r
    let _ := at_characters b hAtlas t h c r
    let F := actualChoices b
    let _ := by_groups b hAtlas t h
    let e := Assembly.of_all_characters b hAtlas t h F (endpoint_group b) (on_families b hAtlas t h c)
    UpperHaar b ∧ (∀ i, LowerHaar (F i).problem) ∧ (∀ i, (F i).problem.Rallis) ∧
    e.Measured b hAtlas t h F ∧ AtParameter b hAtlas t h F e hz a

theorem theorem_2_1_at : Application b hAtlas t h c hz a := by
  let _ := combined_core b hAtlas t h c localProof
  let r := selected_lists b hAtlas t h c
  let _ := without_factors b hAtlas t h c r
  let _ := at_series b hAtlas t h c r
  let _ := at_characters b hAtlas t h c r
  let F := actualChoices b
  let _ := by_groups b hAtlas t h
  let e := Assembly.of_all_characters b hAtlas t h F (endpoint_group b) (on_families b hAtlas t h c)
  obtain ⟨u,l,p,g,y⟩ := theorem_2_1_local b hAtlas t h c
  exact ⟨u,l,p,g,at_parameter b hAtlas t h F e hz a y⟩

end BMSZ.Theory.GoodIntegral.Actual
