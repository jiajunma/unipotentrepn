import CombUnipotent.Theory.GoodIntegralActualFixed

/-! # The integral and Pieri enumeration on the original real groups -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Actual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower GoodCoinvariant GoodParameter GoodDifferential GoodOscillator
open Directional WavefrontRow
open scoped Classical ComplexConjugate

attribute [local instance] GoodCharacter.expanded_character GoodPrimitive.expanded_primitive

variable {D : LocalData} {M : Models} (b : Catalog D M) (hAtlas : OscillatorChoice.SmoothAtlas b)

variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
  (F : Choices (forms b).stages)
open GoodSiegel _root_.ACResult

variable {xs : DualPart} {s : Kind} {z : Signs}
  {q : DualOrbit xs (root s)}
  (hz : Counting.Form xs s z)

theorem same_ideal :
    ideal (output b hAtlas t h F) q hz = ideal (underlying b) q hz := rfl

theorem same_packet :
    Special (output b hAtlas t h F) q hz = Special (underlying b) q hz := rfl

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

variable (e : Comparisons b hAtlas t h F)
  (w : GoodSiegel.Row (fixed b hAtlas t h F e).siegel q z)

omit hNormalizedCenter hInducedSupport hClifford hRegularCharacters hFamilyOrder hGeometricCut
  hATranslation hAFiltration hAFamilies hACartans hVogan hLinearModels hCharacterIndependent
  hCharacterAdditive hNormalizedTrace in
theorem integrals :
    let v := fixed b hAtlas t h F e
    FixedFlags v.siegel ∧ v.siegel.IntegralCycles v.siegel.parabolic.registered.plan :=
  ⟨(fixed b hAtlas t h F e).all_flags,(fixed b hAtlas t h F e).integrals⟩

theorem packet (hz : Counting.Form xs s z) :
    let v := fixed b hAtlas t h F e
    FixedFlags v.siegel ∧ v.siegel.IntegralCycles v.siegel.parabolic.registered.plan ∧
    Finite (Paper.Classes (Special (underlying b) q hz)) ∧
    Construction.count? xs s z = some (Nat.card (Paper.Classes (Special (underlying b) q hz))) ∧
    Classifies (Special (underlying b) q hz)
      (fun x ↦ IntegralAt (M := OscillatorChoice.models b) (b := output b hAtlas t h F) w v.siegel.parabolic.registered.plan (fromPieri q z x)) :=
  (fixed b hAtlas t h F e).packet w hz

end BMSZ.Theory.GoodIntegral.Actual
