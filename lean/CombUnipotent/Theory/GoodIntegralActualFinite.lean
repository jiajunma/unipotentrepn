import CombUnipotent.Theory.GoodIntegralActualMatched

/-! # The matched character tests on the same underlying pair domain -/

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

/-- The comparison only replaces expansion data by matched limits. The scalar
tests are proved directly on the flags, without enlarging the pair domain. -/
abbrev finiteList (E : LocalData) : LocalData :=
  { E with matchedModels := E.expansionModels, expansionModels := ∅ }

theorem restore_finite {E : LocalData} (a : LocalData.MatchedLimitsOn (finiteList E)) :
    LocalData.ExpansionsOn E :=
  fun R hR ↦ R.of_matched (a R hR)

variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
    (c : CycleDataAt b hAtlas t h) (w : ClassicalAt b hAtlas t h)
    (r : FactorModels (ordinaryList b hAtlas t h c w))

variable {xs : DualPart} {s : Kind} {z : Signs} {q : DualOrbit xs (root s)}

abbrev finiteInputs := finiteList (expansionList b hAtlas t h c w r)

theorem finite_domains :
    (finiteInputs b hAtlas t h c w r).matchedModels = flagGerms b hAtlas t h c w ∧
    (finiteInputs b hAtlas t h c w r).expansionModels = ∅ ∧
    (finiteInputs b hAtlas t h c w r).germs = ∅ := ⟨rfl,rfl,rfl⟩

variable [hr : Fact (LocalData.RegularTraceOn (factorList b hAtlas t h c w r))]
  [hm : Fact (LocalData.MatchedLimitsOn (finiteInputs b hAtlas t h c w r))]

include w r in
theorem finite_recover :
    Fact (LocalData.TopWavefrontOn (familyList b hAtlas t h (actualChoices b) c)) :=
  expansion_recover b hAtlas t h c w r (hx := ⟨restore_finite (E := expansionList b hAtlas t h c w r) hm.out⟩)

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

theorem theorem_2_1_at_finite
    (hz : Counting.Form xs s z)
    (d : let _ := group_trace b hAtlas t h c w (realizeModels r)
         let _ := finite_recover b hAtlas t h c w r
         AtOrbit b hAtlas t h c q z) :
    let _ := group_trace b hAtlas t h c w (realizeModels r)
    let _ := finite_recover b hAtlas t h c w r
    Application b hAtlas t h c hz d := by
  let _ := group_trace b hAtlas t h c w (realizeModels r)
  let _ := finite_recover b hAtlas t h c w r
  exact theorem_2_1_at b hAtlas t h c hz d

end BMSZ.Theory.GoodIntegral.Actual
