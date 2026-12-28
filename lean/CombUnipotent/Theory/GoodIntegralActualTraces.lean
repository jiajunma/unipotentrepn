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

variable {D : LocalData} {M : Models} (b : Catalog D M)

open WavefrontRow.Incidence.Germs
variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
variable (c : CycleDataAt b t h) (w : TestsAt b t h)

def tracesAt : Set NuclearModel :=
  {Q | ∃ (a : LocalAssumptions (core b)) (q : LocalAssumptions (@testList D M b a)),
    letI := a
    letI := q
    Q ∈ traceSet b t h (actualChoices b) w (canonicalHaar b t h (actualChoices b) w)}

theorem tracesAt_eq [a : LocalAssumptions (core b)] [q : LocalAssumptions (testList b)] :
    tracesAt b t h w = traceSet b t h (actualChoices b) w (canonicalHaar b t h (actualChoices b) w) := by
  ext R
  exact ⟨fun ⟨_,_,r⟩ ↦ r,fun r ↦ ⟨a,q,r⟩⟩

def kernelsAt : Set KernelProblem :=
  {Q | ∃ (a : LocalAssumptions (core b)) (q : LocalAssumptions (@testList D M b a)),
    letI := a
    letI := q
    Q ∈ kernelSet b t h (actualChoices b) w (canonicalHaar b t h (actualChoices b) w)}

theorem kernelsAt_eq [a : LocalAssumptions (core b)] [q : LocalAssumptions (testList b)] :
    kernelsAt b t h w = kernelSet b t h (actualChoices b) w (canonicalHaar b t h (actualChoices b) w) := by
  ext R
  exact ⟨fun ⟨_,_,r⟩ ↦ r,fun r ↦ ⟨a,q,r⟩⟩

/-- The Haar measure on the parabolic product is determined by the measures in
the tests. No normalized induction formula is added to the trace table. -/
def smoothList : LocalData :=
  let E := noTop (combinedList b t h c)
  { E with
    germs := E.germs ∪ germEntries b t h c w
    nuclearModels := E.nuclearModels ∪ tracesAt b t h w
    kernelProblems := E.kernelProblems ∪ kernelsAt b t h w }

theorem smooth_iff :
    LocalAssumptions (smoothList b t h c w) ↔
    LocalAssumptions (noTop (combinedList b t h c)) ∧
      (∀ R ∈ germEntries b t h c w, R.Ordinary) ∧
      (∀ Q ∈ tracesAt b t h w, Q.Valid) ∧
      (∀ Q ∈ kernelsAt b t h w, Q.Expanded) := by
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

theorem recoverHC (z : LocalAssumptions (smoothList b t h c w)) :
    LocalAssumptions (hcList b t h c w) := by
  obtain ⟨a,g,v,e⟩ := (smooth_iff b t h c w).mp z
  refine (hc_iff b t h c w).mpr ⟨a,fun R r ↦ ⟨g R r,?_⟩⟩
  obtain ⟨j,q,r⟩ := r
  let _ := j
  let _ := q
  exact formula_of_canonical b t h (actualChoices b) w
    (fun Q hQ ↦ v Q ⟨j,q,hQ⟩) (fun Q hQ ↦ e Q ⟨j,q,hQ⟩) c R r

theorem theorem_2_1_smooth [a : LocalAssumptions (smoothList b t h c w)] :
    let hc := recoverHC b t h c w a
    let z := hc_recover b t h c w hc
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
  let _ := recoverHC b t h c w a
  exact theorem_2_1_HC b t h c w

end BMSZ.Theory.GoodIntegral.Actual
