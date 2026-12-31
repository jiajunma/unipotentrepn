import CombUnipotent.Theory.GoodIntegralActualCombine

/-! # Simultaneous induction and classification with just the selected geometric tests -/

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

open SiegelEndpoint (endpoint)
variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
  (F : Choices (forms b).stages)
  (f : FrameChoices b hAtlas t h F) (c : CharacterCycles b hAtlas t h F)

theorem support_domains :
    (combined b hAtlas t h F f c).inductionFrames =
      (fun S ↦ D.inductionFrames S ∪ (selected b hAtlas t h F f c).inductionFrames S) ∧
    (combined b hAtlas t h F f c).parabolics =
      D.parabolics ∪ (selected b hAtlas t h F f c).parabolics := ⟨rfl,rfl⟩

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
  [hNormalizedTrace : Fact (LocalData.NormalizedTraceOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn (scope b hAtlas t h F))]
  [hSmoothVectors : Fact (LocalData.SmoothVectorsOn (scope b hAtlas t h F))]
  [Fact (LocalData.InducedSupportOn (selected b hAtlas t h F f c))]
  [Fact (LocalData.SchmidVilonenOn (selected b hAtlas t h F f c))]
  [Fact (LocalData.WavefrontInductionOn (selected b hAtlas t h F f c))]

/-- The target cycle value is a conclusion. Only the geometric
frames of the available histories are added to the lists. -/
theorem Criteria.on_selected :

    Result b hAtlas t h F (Comparisons.of_selected b hAtlas t h F f c) := by

  exact result b hAtlas t h F _

end BMSZ.Theory.GoodIntegral.Actual
