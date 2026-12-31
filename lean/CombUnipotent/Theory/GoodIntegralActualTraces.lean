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

variable {D : LocalData} {M : Models} (b : Catalog D M) (hAtlas : OscillatorChoice.SmoothAtlas b)

open WavefrontRow.Incidence.Germs
variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
variable (c : CycleDataAt b hAtlas t h) (w : TestsAt b hAtlas t h)

def tracesAt : Set NuclearModel :=
  traceSet b hAtlas t h (actualChoices b) w (canonicalHaar b hAtlas t h (actualChoices b) w)

theorem tracesAt_eq :
    tracesAt b hAtlas t h w = traceSet b hAtlas t h (actualChoices b) w (canonicalHaar b hAtlas t h (actualChoices b) w) := rfl

def kernelsAt : Set KernelProblem :=
  kernelSet b hAtlas t h (actualChoices b) w (canonicalHaar b hAtlas t h (actualChoices b) w)

theorem kernelsAt_eq :
    kernelsAt b hAtlas t h w = kernelSet b hAtlas t h (actualChoices b) w (canonicalHaar b hAtlas t h (actualChoices b) w) := rfl

/-- The Haar measure on the parabolic product is determined by the measures in
the tests. No normalized induction formula is added to the trace table. -/
abbrev smoothList : LocalData :=
  let E := noTop (combinedList b hAtlas t h c)
  { E with
    germs := E.germs ∪ germEntries b hAtlas t h c w
    nuclearModels := E.nuclearModels ∪ tracesAt b hAtlas t h w
    kernelProblems := E.kernelProblems ∪ kernelsAt b hAtlas t h w }

theorem smooth_iff :
    LocalData.AsymptoticsOn (smoothList b hAtlas t h c w) ∧
    LocalData.NuclearTraceOn (smoothList b hAtlas t h c w) ∧
    LocalData.KernelExpansionOn (smoothList b hAtlas t h c w) ↔
      (∀ R ∈ germEntries b hAtlas t h c w, R.Ordinary) ∧
      (∀ Q ∈ tracesAt b hAtlas t h w, Q.Valid) ∧
      (∀ Q ∈ kernelsAt b hAtlas t h w, Q.Expanded) := by
  constructor
  · rintro ⟨a,v,e⟩
    exact ⟨fun Q r ↦ a Q (.inr r),
      fun Q r ↦ v Q (.inr r),
      fun Q r ↦ e Q (.inr r)⟩
  rintro ⟨a,v,e⟩
  exact ⟨fun Q r ↦ r.elim (fun h ↦ False.elim h) (a Q),
    fun Q r ↦ r.elim (fun h ↦ False.elim h) (v Q),
    fun Q r ↦ r.elim (fun h ↦ False.elim h) (e Q)⟩

variable [tr : Fact (LocalData.NormalizedTraceOn D)]
  [hAsymptotics : Fact (LocalData.AsymptoticsOn (smoothList b hAtlas t h c w))]
  [hNuclearTrace : Fact (LocalData.NuclearTraceOn (smoothList b hAtlas t h c w))]
  [hKernelExpansion : Fact (LocalData.KernelExpansionOn (smoothList b hAtlas t h c w))]

theorem recoverHC :
    Fact (LocalData.NormalizedTraceOn (hcList b hAtlas t h c w)) := by
  obtain ⟨a,v,e⟩ := (smooth_iff b hAtlas t h c w).mp
    ⟨hAsymptotics.out,hNuclearTrace.out,hKernelExpansion.out⟩
  constructor
  intro L G _ _ p hp
  rcases hp with h₀|h₀
  · exact tr.out _ h₀
  cases h₀ with
  | selected R r =>
    exact formula_of_canonical b hAtlas t h (actualChoices b) w v e c R r

include w in
theorem smooth_recover :
    Fact (LocalData.TopWavefrontOn (familyList b hAtlas t h (actualChoices b) c)) := by
  let _ := recoverHC b hAtlas t h c w
  exact hc_recover b hAtlas t h c w (asym := hAsymptotics)

variable [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hNormalizedCenter : Fact (LocalData.NormalizedCenterOn D)]
  [hInducedSupport : Fact (LocalData.InducedSupportOn D)]
  [hClifford : Fact (LocalData.CliffordOn D)]
  [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)]
  [hATranslation : Fact (LocalData.ATranslationOn D)]
  [hAFiltration : Fact (LocalData.AFiltrationOn D)]
  [hAFamilies : Fact (LocalData.AFamiliesOn D)] [hACartans : Fact (LocalData.ACartansOn D)]
  [hVogan : Fact (LocalData.VoganOn D)] [hLinearModels : Fact (LocalData.LinearModelsOn D)]
  [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn D)]
  [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn D)]
  [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
  [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)]

  [hPrimitive : Fact (LocalData.PrimitiveOn (scope b hAtlas t h (actualChoices b)))]
  [hSmoothVectors : Fact (LocalData.SmoothVectorsOn (scope b hAtlas t h (actualChoices b)))]
  [hFamilySchmidVilonen : Fact (LocalData.FamilySchmidVilonenOn (familyList b hAtlas t h (actualChoices b) c))]

theorem theorem_2_1_smooth :
    let _ := smooth_recover b hAtlas t h c w
    let F := actualChoices b
    let e := Assembly.of_all_characters b hAtlas t h F (on_families b hAtlas t h c)
    UpperHaar b ∧ (∀ i, LowerHaar (F i).problem) ∧ (∀ i, (F i).problem.Rallis) ∧
    e.Measured b hAtlas t h F ∧ e.Conclusion b hAtlas t h F := by
  let _ := smooth_recover b hAtlas t h c w
  exact theorem_2_1_integrals b hAtlas t h c

end BMSZ.Theory.GoodIntegral.Actual
