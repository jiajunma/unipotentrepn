import CombUnipotent.Theory.GoodIntegralFullResult

/-! # Direct rows need only a family of Levi characters -/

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

variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
  (F : Choices (forms b).stages)

variable [hCharacterAction : Fact (LocalData.CharacterActionOn (scope b hAtlas t h F))]
  [hPrimitive : Fact (LocalData.PrimitiveOn (scope b hAtlas t h F))]
  [hNormalizedCenter : Fact (LocalData.NormalizedCenterOn (scope b hAtlas t h F))]
  [hInducedSupport : Fact (LocalData.InducedSupportOn (scope b hAtlas t h F))]
  [hClifford : Fact (LocalData.CliffordOn (scope b hAtlas t h F))]
  [hRegularCharacters : Fact (LocalData.RegularCharactersOn (scope b hAtlas t h F))]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn (scope b hAtlas t h F))]
  [hGeometricCut : Fact (LocalData.GeometricCutOn (scope b hAtlas t h F))]
  [hATranslation : Fact (LocalData.ATranslationOn (scope b hAtlas t h F))]
  [hAFiltration : Fact (LocalData.AFiltrationOn (scope b hAtlas t h F))]
  [hAFamilies : Fact (LocalData.AFamiliesOn (scope b hAtlas t h F))]
  [hACartans : Fact (LocalData.ACartansOn (scope b hAtlas t h F))]
  [hVogan : Fact (LocalData.VoganOn (scope b hAtlas t h F))]
  [hLinearModels : Fact (LocalData.LinearModelsOn (scope b hAtlas t h F))]
  [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn (scope b hAtlas t h F))]
  [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn (scope b hAtlas t h F))]
  [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn (scope b hAtlas t h F))]
  [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn (scope b hAtlas t h F))]
  [hNormalizedTrace : Fact (LocalData.NormalizedTraceOn (scope b hAtlas t h F))]
  [hSmoothVectors : Fact (LocalData.SmoothVectorsOn (scope b hAtlas t h F))]

set_option maxHeartbeats 1500000 in
theorem Criteria.from_characters
    (l : ∀ i, CharacterInputs (base b hAtlas t h F i) (F i).u ((forms b).covers i.p.tail)
      ((forms b).cycles i.p.tail))
    (s : ∀ i : Index (forms b).stages, ((forms b).stages.obj i.p).sig.kind = .Cstar →
      SupportSources (base b hAtlas t h F i) (F i).u) :
    (Assembly.of_characters b hAtlas t h F l s).Conclusion b hAtlas t h F := by
  exact Assembly.result b hAtlas t h F _

set_option maxHeartbeats 1500000 in
theorem Criteria.from_quotients
    (l : ∀ i, LeviSources (base b hAtlas t h F i) (F i).u ((forms b).covers i.p.tail)
      ((forms b).cycles i.p.tail))
    (s : ∀ i : Index (forms b).stages, ((forms b).stages.obj i.p).sig.kind = .Cstar →
      SupportSources (base b hAtlas t h F i) (F i).u) :
    (Assembly.of_sources b hAtlas t h F l s).Conclusion b hAtlas t h F := by
  exact Assembly.result b hAtlas t h F _

end BMSZ.Theory.GoodIntegral.Actual
