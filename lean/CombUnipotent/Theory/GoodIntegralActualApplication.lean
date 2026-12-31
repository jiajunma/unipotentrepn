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

variable {D : LocalData} {M : Models} (b : Catalog D M) (hAtlas : OscillatorChoice.SmoothAtlas b)

open GoodSiegel _root_.ACResult
open MixedParameter (Key)

variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v)) (c : CycleDataAt b hAtlas t h)
    [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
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
  [hNormalizedTrace : Fact (LocalData.NormalizedTraceOn D)]

  [hPrimitive : Fact (LocalData.PrimitiveOn (scope b hAtlas t h (actualChoices b)))]
  [hSmoothVectors : Fact (LocalData.SmoothVectorsOn (scope b hAtlas t h (actualChoices b)))]
  [hFamilySchmidVilonen : Fact (LocalData.FamilySchmidVilonenOn (familyList b hAtlas t h (actualChoices b) c))]
  [hTopWavefront : Fact (LocalData.TopWavefrontOn (familyList b hAtlas t h (actualChoices b) c))]
    {xs : DualPart} {s : Kind} {z : Signs} (q : DualOrbit xs (root s))

/-- Data for a single orbit and signature on the automatically selected flags. -/
abbrev AtOrbit (z : Signs) :=
    let F := actualChoices b
    let e := Assembly.of_all_characters b hAtlas t h F (on_families b hAtlas t h c)
    ParameterData b hAtlas t h F e q z

variable {q} (hz : Counting.Form xs s z) (a : AtOrbit b hAtlas t h c q z)

/-- All the measured integral statements, the count, and the realization
on the original group. The parameter data occur as an explicit argument. -/
def Application : Prop :=
    let F := actualChoices b
    let e := Assembly.of_all_characters b hAtlas t h F (on_families b hAtlas t h c)
    UpperHaar b ∧ (∀ i, LowerHaar (F i).problem) ∧ (∀ i, (F i).problem.Rallis) ∧
    e.Measured b hAtlas t h F ∧ AtParameter b hAtlas t h F e hz a

theorem theorem_2_1_at : Application b hAtlas t h c hz a := by
  let F := actualChoices b
  let e := Assembly.of_all_characters b hAtlas t h F (on_families b hAtlas t h c)
  obtain ⟨u,l,p,g,y⟩ := theorem_2_1_integrals b hAtlas t h c
  exact ⟨u,l,p,g,at_parameter b hAtlas t h F e hz a y⟩

end BMSZ.Theory.GoodIntegral.Actual
