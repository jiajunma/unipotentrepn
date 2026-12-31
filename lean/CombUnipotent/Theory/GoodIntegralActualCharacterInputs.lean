import CombUnipotent.Theory.GoodIntegralActualFinite
import CombUnipotent.Theory.GoodIntegralActualNoLength

/-! # Classification from ordinary characters and Howe pairings on the specified groups -/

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
    (c : CycleDataAt b hAtlas t h) (w : ClassicalAt b hAtlas t h)
    (r : FactorModels (ordinaryList b hAtlas t h c w))

variable {xs : DualPart} {s : Kind} {z : Signs} {q : DualOrbit xs (root s)}

open OscillatorChoice.Rallis.CW

/-- Drop the optional transition indices after the finite trace comparison. -/
abbrev characterInputs : LocalData :=
  omitLengths (finiteInputs b hAtlas t h c w r)

theorem character_domains :
    let E := characterInputs b hAtlas t h c w r
    E.principalGroups = ∅ ∧
    E.expansionModels = ∅ ∧ E.germs = ∅ ∧ E.matchedModels = flagGerms b hAtlas t h c w ∧
    E.scalarSeries = ∅ :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem character_recover (v : LocalData.CharacterIndependentOn (characterInputs b hAtlas t h c w r)) :
    LocalData.CharacterIndependentOn D := v

section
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
  [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn (scope b hAtlas t h (actualChoices b)))]
  [hSmoothVectors : Fact (LocalData.SmoothVectorsOn (scope b hAtlas t h (actualChoices b)))]
  [hFamilySchmidVilonen : Fact (LocalData.FamilySchmidVilonenOn (familyList b hAtlas t h (actualChoices b) c))]
  [hr : Fact (LocalData.RegularTraceOn (factorList b hAtlas t h c w r))]
  [hm : Fact (LocalData.MatchedLimitsOn (finiteInputs b hAtlas t h c w r))]
  [hi : Fact (LocalData.CharacterIndependentOn (characterInputs b hAtlas t h c w r))]

theorem theorem_2_1_by_characters
    (hz : Counting.Form xs s z)
    (d : let chars : LocalData.CharacterIndependentOn D :=
           character_recover b hAtlas t h c w r hi.out
         let _ : Fact (LocalData.CharacterIndependentOn D) := ⟨chars⟩
         let _ := group_trace b hAtlas t h c w (realizeModels r)
         let _ := finite_recover b hAtlas t h c w r
         AtOrbit b hAtlas t h c q z) :
    let chars : LocalData.CharacterIndependentOn D := character_recover b hAtlas t h c w r hi.out
    let _ : Fact (LocalData.CharacterIndependentOn D) := ⟨chars⟩
    let _ := group_trace b hAtlas t h c w (realizeModels r)
    let _ := finite_recover b hAtlas t h c w r
    Application b hAtlas t h c hz d := by
  let chars : LocalData.CharacterIndependentOn D := character_recover b hAtlas t h c w r hi.out
  let _ : Fact (LocalData.CharacterIndependentOn D) := ⟨chars⟩
  let _ := group_trace b hAtlas t h c w (realizeModels r)
  let _ := finite_recover b hAtlas t h c w r
  exact theorem_2_1_at b hAtlas t h c hz d

end

/-- The alternative distribution argument uses the actual doubled groups.
Its extra tests are confined to this argument. -/
abbrev beforeAmbients : LocalData :=
  { finiteInputs b hAtlas t h c w r with principalGroups := doubledDomain b }

theorem before_ambients_groups :
    (beforeAmbients b hAtlas t h c w r).principalGroups = doubledDomain b := rfl

theorem full_ambients_iff :
    LocalData.CharacterIndependentOn (Images.Ordinary.onAmbients (beforeAmbients b hAtlas t h c w r)) ↔
      LocalData.CharacterIndependentOn (finiteInputs b hAtlas t h c w r) ∧
      ∀ R ∈ doubledDomain b, Images.Ordinary.OnGroup R := by
  exact Images.Ordinary.onAmbients_iff (beforeAmbients b hAtlas t h c w r)

theorem principal_ambients_iff :
    LocalData.CharacterIndependentOn (Images.Ordinary.onAmbients (beforeAmbients b hAtlas t h c w r)) ↔
      LocalData.CharacterIndependentOn (finiteInputs b hAtlas t h c w r) ∧
      LocalData.CharacterIndependentOn (principalList b) := by
  rw [full_ambients_iff, principal_pair_iff, doubled_eq]
  apply and_congr_right
  intro _
  refine ⟨fun p i ↦ p _ ⟨i,rfl⟩, ?_⟩
  rintro p _ ⟨i,rfl⟩
  exact p i

theorem recover_ambients
    (a : LocalData.CharacterIndependentOn (Images.Ordinary.onAmbients (beforeAmbients b hAtlas t h c w r))) :
    LocalData.CharacterIndependentOn (characterInputs b hAtlas t h c w r) :=
  ((full_ambients_iff b hAtlas t h c w r).mp a).1

variable (χ : Images.Ordinary.Distributions (beforeAmbients b hAtlas t h c w r))

/-- One can register ordinary distributions on all the ambient groups,
without postulating independence on the finite-rank test subspace. -/
abbrev distributionInputs :=
  omitLengths (Images.Ordinary.fullList (beforeAmbients b hAtlas t h c w r) χ)

theorem distribution_domains :
    let E := distributionInputs b hAtlas t h c w r χ
    E.principalGroups = ∅ ∧ E.scalarSeries = ∅ ∧
    E.expansionModels = ∅ ∧ E.germs = ∅ ∧ E.matchedModels = flagGerms b hAtlas t h c w :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

variable [hv : Fact (LocalData.RegularTraceOn (distributionInputs b hAtlas t h c w r χ))]
  [hi : Fact (LocalData.CharacterIndependentOn (distributionInputs b hAtlas t h c w r χ))]

include χ hv hi in
theorem distribution_recover :
    LocalData.CharacterIndependentOn (characterInputs b hAtlas t h c w r) := by
  apply recover_ambients b hAtlas t h c w r
  exact Images.Ordinary.full_restrict (beforeAmbients b hAtlas t h c w r) χ hv.out hi.out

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
  [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn (scope b hAtlas t h (actualChoices b)))]
  [hSmoothVectors : Fact (LocalData.SmoothVectorsOn (scope b hAtlas t h (actualChoices b)))]
  [hFamilySchmidVilonen : Fact (LocalData.FamilySchmidVilonenOn (familyList b hAtlas t h (actualChoices b) c))]
  [hm : Fact (LocalData.MatchedLimitsOn (finiteInputs b hAtlas t h c w r))]

theorem theorem_2_1_by_distributions
    (hz : Counting.Form xs s z)
    (d : let _ : Fact (LocalData.RegularTraceOn (factorList b hAtlas t h c w r)) :=
           ⟨fun Q hQ ↦ hv.out Q (.inl hQ)⟩
         let chars : LocalData.CharacterIndependentOn D :=
           character_recover b hAtlas t h c w r (distribution_recover b hAtlas t h c w r χ)
         let _ : Fact (LocalData.CharacterIndependentOn D) := ⟨chars⟩
         let _ := group_trace b hAtlas t h c w (realizeModels r)
         let _ := finite_recover b hAtlas t h c w r
         AtOrbit b hAtlas t h c q z) :
    let _ : Fact (LocalData.RegularTraceOn (factorList b hAtlas t h c w r)) :=
      ⟨fun Q hQ ↦ hv.out Q (.inl hQ)⟩
    let chars : LocalData.CharacterIndependentOn D :=
      character_recover b hAtlas t h c w r (distribution_recover b hAtlas t h c w r χ)
    let _ : Fact (LocalData.CharacterIndependentOn D) := ⟨chars⟩
    let _ := group_trace b hAtlas t h c w (realizeModels r)
    let _ := finite_recover b hAtlas t h c w r
    Application b hAtlas t h c hz d := by
  let _ : Fact (LocalData.RegularTraceOn (factorList b hAtlas t h c w r)) :=
    ⟨fun Q hQ ↦ hv.out Q (.inl hQ)⟩
  let chars : LocalData.CharacterIndependentOn D :=
    character_recover b hAtlas t h c w r (distribution_recover b hAtlas t h c w r χ)
  let _ : Fact (LocalData.CharacterIndependentOn D) := ⟨chars⟩
  let _ := group_trace b hAtlas t h c w (realizeModels r)
  let _ := finite_recover b hAtlas t h c w r
  exact theorem_2_1_at b hAtlas t h c hz d

end BMSZ.Theory.GoodIntegral.Actual
