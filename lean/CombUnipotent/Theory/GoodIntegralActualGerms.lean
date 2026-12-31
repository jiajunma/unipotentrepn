import CombUnipotent.Theory.GoodIntegralActualRegistryEquiv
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

variable {D : LocalData} {M : Models} (b : Catalog D M) (hAtlas : OscillatorChoice.SmoothAtlas b)

open WavefrontRow.Incidence.Germs
variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))

theorem realized_germ  (F : Choices (forms b).stages)
    (c : CharacterCycles b hAtlas t h F) (w : TestSystems b hAtlas t h F)
    (i : Available b hAtlas t h F) (f : GoodAt b hAtlas t h F i) :
    Realized (germAt b hAtlas t h F c w i f) := by
  have r := ranges (F i.val).u (F i.val).problem.setup
  exact ⟨r.1, middle_dimension (F i.val).u (F i.val).problem.setup,
    r.2, fun j ↦ ⟨j,rfl⟩⟩

/-- Test functions and Haar measures for the actual sections.
They can be specified before asking for any character identity. -/
abbrev TestsAt :=
  TestSystems b hAtlas t h (actualChoices b)

variable (c : CycleDataAt b hAtlas t h) (w : TestsAt b hAtlas t h)

def germEntries : Set ScopedCharacter :=
  germSet b hAtlas t h (actualChoices b) c w

theorem entries_eq :
    germEntries b hAtlas t h c w = germSet b hAtlas t h (actualChoices b) c w := rfl

theorem covered : Covers (combinedList b hAtlas t h c) (germEntries b hAtlas t h c w) := by
  rintro _ ⟨i,f,rfl⟩
  exact ⟨germAt b hAtlas t h (actualChoices b) c w i f,
    ⟨i,f,rfl⟩,rfl,realized_germ b hAtlas t h (actualChoices b) c w i f⟩

/-- The ordinary expansions and normalized trace formula replace the
induced top cycle formula. The other domains are unchanged. -/
abbrev hcList : LocalData :=
  withGerms (combinedList b hAtlas t h c) (germEntries b hAtlas t h c w)

theorem hc_iff :
    LocalData.NormalizedTraceOn (hcList b hAtlas t h c w) ∧
    LocalData.AsymptoticsOn (hcList b hAtlas t h c w) ↔
    (LocalData.NormalizedTraceOn D ∧ LocalData.AsymptoticsOn (combinedList b hAtlas t h c)) ∧
      ∀ R ∈ germEntries b hAtlas t h c w, R.Ordinary ∧ R.p.Formula :=
  separate_iff _ _

theorem hc_recover
    [tr : Fact (LocalData.NormalizedTraceOn (hcList b hAtlas t h c w))]
    [asym : Fact (LocalData.AsymptoticsOn (hcList b hAtlas t h c w))] :
    Fact (LocalData.TopWavefrontOn (familyList b hAtlas t h (actualChoices b) c)) :=
  ⟨restore (combinedList b hAtlas t h c) (germEntries b hAtlas t h c w)
    tr.out asym.out (covered b hAtlas t h c w)⟩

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
  [tr : Fact (LocalData.NormalizedTraceOn (hcList b hAtlas t h c w))]
  [asym : Fact (LocalData.AsymptoticsOn (hcList b hAtlas t h c w))]

theorem theorem_2_1_HC :
    let _ := hc_recover b hAtlas t h c w
    let F := actualChoices b
    let e := Assembly.of_all_characters b hAtlas t h F (on_families b hAtlas t h c)
    UpperHaar b ∧ (∀ i, LowerHaar (F i).problem) ∧ (∀ i, (F i).problem.Rallis) ∧
    e.Measured b hAtlas t h F ∧ e.Conclusion b hAtlas t h F := by
  let _ := hc_recover b hAtlas t h c w
  have : Fact (LocalData.NormalizedTraceOn D) :=
    ⟨((hc_iff b hAtlas t h c w).mp ⟨tr.out,asym.out⟩).1.1⟩
  exact theorem_2_1_integrals b hAtlas t h c

end BMSZ.Theory.GoodIntegral.Actual
