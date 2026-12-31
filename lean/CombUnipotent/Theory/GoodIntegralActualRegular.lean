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

variable {D : LocalData} {M : Models} (b : Catalog D M) (hAtlas : OscillatorChoice.SmoothAtlas b)

open WavefrontRow.Incidence.Germs
open WavefrontRow.Incidence.Germs.Column
variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))

/-- A choice of test spaces. The second field concerns smoothness and
membership of compact averages, independently of all trace identities. -/
structure CharacterTests where
  tests : TestsAt b hAtlas t h
  averages : testConvention b hAtlas t h (actualChoices b) tests

variable (c : CycleDataAt b hAtlas t h) (w : CharacterTests b hAtlas t h)

def charactersAt : Set CharacterModel :=
  characterSet b hAtlas t h (actualChoices b) w.tests

theorem charactersAt_eq :
    charactersAt b hAtlas t h w = characterSet b hAtlas t h (actualChoices b) w.tests := rfl

/-- The very same single-group character problems, now with their actual group topologies. -/
theorem forget_characters  :
    CharacterModel.toNuclearModel '' charactersAt b hAtlas t h w = tracesAt b hAtlas t h w.tests := by
  rw [charactersAt_eq,tracesAt_eq,character_image]

/-- Add just the ordinary expansions and the single-group HC character rules. -/
abbrev regularList : LocalData :=
  let E := noTop (combinedList b hAtlas t h c)
  { E with
    germs := E.germs ∪ germEntries b hAtlas t h c w.tests
    regularModels := E.regularModels ∪ charactersAt b hAtlas t h w }

theorem regular_iff :
    LocalData.AsymptoticsOn (regularList b hAtlas t h c w) ∧
    LocalData.RegularTraceOn (regularList b hAtlas t h c w) ↔
      (∀ R ∈ germEntries b hAtlas t h c w.tests, R.Ordinary) ∧
      (∀ Q ∈ charactersAt b hAtlas t h w, Q.Valid) := by
  constructor
  · rintro ⟨a,v⟩
    exact ⟨fun Q r ↦ a Q (.inr r),
      fun Q r ↦ v Q (.inr r)⟩
  rintro ⟨a,v⟩
  exact ⟨fun Q r ↦ r.elim (fun h ↦ False.elim h) (a Q),
    fun Q r ↦ r.elim (fun h ↦ False.elim h) (v Q)⟩

variable [tr : Fact (LocalData.NormalizedTraceOn D)]
  [hAsymptotics : Fact (LocalData.AsymptoticsOn (regularList b hAtlas t h c w))]
  [hRegularTrace : Fact (LocalData.RegularTraceOn (regularList b hAtlas t h c w))]

theorem regular_to_hc :
    Fact (LocalData.NormalizedTraceOn (hcList b hAtlas t h c w.tests)) := by
  obtain ⟨a,v⟩ := (regular_iff b hAtlas t h c w).mp
    ⟨hAsymptotics.out,hRegularTrace.out⟩
  constructor
  intro L G _ _ p hp
  rcases hp with h₀|h₀
  · exact tr.out _ h₀
  cases h₀ with
  | selected R r =>
    exact formula_of_regular b hAtlas t h (actualChoices b) w.tests w.averages v c R r

include w in
theorem regular_recover :
    Fact (LocalData.TopWavefrontOn (familyList b hAtlas t h (actualChoices b) c)) := by
  let _ := regular_to_hc b hAtlas t h c w
  exact hc_recover b hAtlas t h c w.tests (asym := hAsymptotics)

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

theorem theorem_2_1_regular :
    let _ := regular_recover b hAtlas t h c w
    let F := actualChoices b
    let e := Assembly.of_all_characters b hAtlas t h F (on_families b hAtlas t h c)
    UpperHaar b ∧ (∀ i, LowerHaar (F i).problem) ∧ (∀ i, (F i).problem.Rallis) ∧
    e.Measured b hAtlas t h F ∧ e.Conclusion b hAtlas t h F := by
  let _ := regular_recover b hAtlas t h c w
  exact theorem_2_1_integrals b hAtlas t h c

end BMSZ.Theory.GoodIntegral.Actual
