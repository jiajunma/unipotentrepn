import CombUnipotent.Theory.GoodIntegralActualMeasured
import CombUnipotent.Theory.GoodIntegralActualByFamily

/-! # Absolute convergence, the two quotient orders and Theorem 2.1 -/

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

variable (c : CharacterCycles b hAtlas t h (actualChoices b))
  [hFamilySchmidVilonen : Fact (LocalData.FamilySchmidVilonenOn (familyList b hAtlas t h (actualChoices b) c))]
  [hTopWavefront : Fact (LocalData.TopWavefrontOn (familyList b hAtlas t h (actualChoices b) c))]

/-- On the specified real forms, the analytic estimates cover the exact charts
and the entire integral plan used for the Pieri classification. -/
theorem theorem_2_1_integrals :
    let F := actualChoices b
    let e := Assembly.of_all_characters b hAtlas t h F (on_families b hAtlas t h c)
    UpperHaar b ∧ (∀ i, LowerHaar (F i).problem) ∧ (∀ i, (F i).problem.Rallis) ∧
    e.Measured b hAtlas t h F ∧ e.Conclusion b hAtlas t h F := by
  obtain ⟨u,l,r,g⟩ := by_families b hAtlas t h c
  exact ⟨u,l,r,Assembly.measured b hAtlas t h _ _,g⟩

end BMSZ.Theory.GoodIntegral.Actual
