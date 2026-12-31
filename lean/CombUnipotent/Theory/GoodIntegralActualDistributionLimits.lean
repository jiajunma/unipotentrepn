import CombUnipotent.Theory.GoodIntegralActualSingleLimits
import CombUnipotent.Theory.GoodIntegralOscillatorCWOrderList

/-! # Theorem 2.1 with ambient distributions and separate single-group limits -/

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

open OscillatorChoice.Rallis.CW.Images.Ordinary

variable (χ : Distributions (beforeAmbients b hAtlas t h c w r))

abbrev orderInputs := noLimits (omitLengths (orderList (beforeAmbients b hAtlas t h c w r) χ))

theorem order_domains :
    let E := orderInputs b hAtlas t h c w r χ
    E.principalGroups = ∅ ∧ E.scalarSeries = ∅ ∧
    E.germs = ∅ ∧ E.matchedModels = ∅ ∧ E.expansionModels = ∅ ∧ E.topFamilies = ∅ ∧
    E.regularModels = (singleInputs b hAtlas t h c w r).regularModels :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

variable [hi : Fact (LocalData.CharacterIndependentOn (orderInputs b hAtlas t h c w r χ))]

theorem order_recover (j : orderTraces (beforeAmbients b hAtlas t h c w r) χ) :
    LocalData.CharacterIndependentOn (characterInputs b hAtlas t h c w r) := by
  apply recover_ambients b hAtlas t h c w r
  exact order_restrict (beforeAmbients b hAtlas t h c w r) χ hi.out j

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

theorem theorem_2_1_by_order
    (j : orderTraces (beforeAmbients b hAtlas t h c w r) χ)
    (l : SingleAt b hAtlas t h c w)
    (hz : Counting.Form xs s z)
    (d : let _ := single_recover b hAtlas t h c w r l
         let chars : LocalData.CharacterIndependentOn D :=
           character_recover b hAtlas t h c w r (order_recover b hAtlas t h c w r χ j)
         let _ : Fact (LocalData.CharacterIndependentOn D) := ⟨chars⟩
         let _ := group_trace b hAtlas t h c w (realizeModels r)
         let _ := finite_recover b hAtlas t h c w r
         AtOrbit b hAtlas t h c q z) :
    let _ := single_recover b hAtlas t h c w r l
    let chars : LocalData.CharacterIndependentOn D :=
      character_recover b hAtlas t h c w r (order_recover b hAtlas t h c w r χ j)
    let _ : Fact (LocalData.CharacterIndependentOn D) := ⟨chars⟩
    let _ := group_trace b hAtlas t h c w (realizeModels r)
    let _ := finite_recover b hAtlas t h c w r
    Application b hAtlas t h c hz d := by
  let _ := single_recover b hAtlas t h c w r l
  let chars : LocalData.CharacterIndependentOn D :=
    character_recover b hAtlas t h c w r (order_recover b hAtlas t h c w r χ j)
  let _ : Fact (LocalData.CharacterIndependentOn D) := ⟨chars⟩
  let _ := group_trace b hAtlas t h c w (realizeModels r)
  let _ := finite_recover b hAtlas t h c w r
  exact theorem_2_1_at b hAtlas t h c hz d

end BMSZ.Theory.GoodIntegral.Actual
