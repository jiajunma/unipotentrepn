import CombUnipotent.Theory.GoodIntegralActualGerms
import CombUnipotent.Theory.WavefrontGermHaarTables

/-! # Recovering the induced character formula from single-group traces on the chosen flags -/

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
variable (c : CycleDataAt b hAtlas t h) (w : TestsAt b hAtlas t h)

def tracesAt : Set NuclearModel :=
  {Q | ∃ (a : LocalAssumptions (core b)),
    letI := a
    Q ∈ traceSet b hAtlas t h (actualChoices b) w (canonicalHaar b hAtlas t h (actualChoices b) w)}

theorem tracesAt_eq [a : LocalAssumptions (core b)] :
    tracesAt b hAtlas t h w = traceSet b hAtlas t h (actualChoices b) w (canonicalHaar b hAtlas t h (actualChoices b) w) := by
  ext R
  exact ⟨fun ⟨_,r⟩ ↦ r,fun r ↦ ⟨a,r⟩⟩

def kernelsAt : Set KernelProblem :=
  {Q | ∃ (a : LocalAssumptions (core b)),
    letI := a
    Q ∈ kernelSet b hAtlas t h (actualChoices b) w (canonicalHaar b hAtlas t h (actualChoices b) w)}

theorem kernelsAt_eq [a : LocalAssumptions (core b)] :
    kernelsAt b hAtlas t h w = kernelSet b hAtlas t h (actualChoices b) w (canonicalHaar b hAtlas t h (actualChoices b) w) := by
  ext R
  exact ⟨fun ⟨_,r⟩ ↦ r,fun r ↦ ⟨a,r⟩⟩

/-- The Haar measure on the parabolic product is determined by the measures in
the tests. No normalized induction formula is added to the trace table. -/
def smoothList : LocalData :=
  let E := noTop (combinedList b hAtlas t h c)
  { E with
    germs := E.germs ∪ germEntries b hAtlas t h c w
    nuclearModels := E.nuclearModels ∪ tracesAt b hAtlas t h w
    kernelProblems := E.kernelProblems ∪ kernelsAt b hAtlas t h w }

theorem smooth_iff :
    LocalAssumptions (smoothList b hAtlas t h c w) ↔
    LocalAssumptions (noTop (combinedList b hAtlas t h c)) ∧
      (∀ R ∈ germEntries b hAtlas t h c w, R.Ordinary) ∧
      (∀ Q ∈ tracesAt b hAtlas t h w, Q.Valid) ∧
      (∀ Q ∈ kernelsAt b hAtlas t h w, Q.Expanded) := by
  constructor
  · intro a
    exact ⟨{a with
      asymptotics := fun R r ↦ a.asymptotics R (.inl r)
      nuclearTrace := fun Q q ↦ a.nuclearTrace Q (.inl q)
      kernelExpansion := fun Q q ↦ a.kernelExpansion Q (.inl q)},
      fun R r ↦ a.asymptotics R (.inr r),
      fun Q q ↦ a.nuclearTrace Q (.inr q),
      fun Q q ↦ a.kernelExpansion Q (.inr q)⟩
  rintro ⟨a,g,v,e⟩
  exact {a with
    asymptotics := fun R r ↦ Or.elim r (a.asymptotics R) (g R)
    nuclearTrace := fun Q q ↦ Or.elim q (a.nuclearTrace Q) (v Q)
    kernelExpansion := fun Q q ↦ Or.elim q (a.kernelExpansion Q) (e Q)}

theorem recoverHC (z : LocalAssumptions (smoothList b hAtlas t h c w)) :
    LocalAssumptions (hcList b hAtlas t h c w) := by
  obtain ⟨a,g,v,e⟩ := (smooth_iff b hAtlas t h c w).mp z
  refine (hc_iff b hAtlas t h c w).mpr ⟨a,fun R r ↦ ⟨g R r,?_⟩⟩
  obtain ⟨j,r⟩ := r
  let _ := j
  exact formula_of_canonical b hAtlas t h (actualChoices b) w
    (fun Q hQ ↦ v Q ⟨j,hQ⟩) (fun Q hQ ↦ e Q ⟨j,hQ⟩) c R r

theorem theorem_2_1_smooth [a : LocalAssumptions (smoothList b hAtlas t h c w)] :
    let hc := recoverHC b hAtlas t h c w a
    let z := hc_recover b hAtlas t h c w hc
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
  let _ := recoverHC b hAtlas t h c w a
  exact theorem_2_1_HC b hAtlas t h c w

end BMSZ.Theory.GoodIntegral.Actual
