import CombUnipotent.Theory.GoodIntegralActualPrincipal
import CombUnipotent.Theory.GoodIntegralFullCriteria
import CombUnipotent.Theory.GoodIntegralResidualOnce

/-! # The same Haar forms, induced support and classification on every flag -/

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

section
variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
  (F : Choices (forms b).stages)

variable [hSmoothVectors : Fact (LocalData.SmoothVectorsOn (scope b hAtlas t h F))]

set_option maxHeartbeats 2400000 in
/-- For every flag the integral comparison bounds the support of the induced section. -/
theorem Assembly.of_all_characters
    (l : ∀ i, CharacterInputs (base b hAtlas t h F i) (F i).u ((forms b).covers i.p.tail)
      ((forms b).cycles i.p.tail)) : Assembly b hAtlas t h F := by
  refine ⟨fun i ↦ ?_⟩
  let m := base b hAtlas t h F i
  let u := (F i).u
  let A := (forms b).stages.obj i.p.tail
  let a := (forms b).covers i.p.tail
  have e := (forms b).cycles i.p.tail
  have hv : GoodDirections.Full A.toClassicalGroup A.dirs :=
    (lie b t).velocities _ _ (parameter i.p.tail).valid
  have hc : GoodGrowth.CompactTopology A :=
    GoodSobolev.topology_of_globalization ((lie b t).velocities.painted i.p.tail)
      (hSmoothVectors.out A ⟨_,i.p.tail,rfl⟩)
  exact (l i).full m u a e hv hc

end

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

/-- The normalized flags, Haar integrals, classification and unitarity.
All support bounds follow from the same fixed flag comparison. -/
theorem by_characters
    (l : ∀ i, CharacterInputs (base b hAtlas t h (actualChoices b) i) (actualChoices b i).u
      ((forms b).covers i.p.tail) ((forms b).cycles i.p.tail)) :
    let F := actualChoices b
    UpperHaar b ∧ (∀ i, LowerHaar (F i).problem) ∧ (∀ i, (F i).problem.Rallis) ∧
    (Assembly.of_all_characters b hAtlas t h F l).Conclusion b hAtlas t h F := by
  exact ⟨upper_haar b,lower_haar b,fun i ↦ (actualChoices b i).native_rallis,
    Assembly.result b hAtlas t h _ _⟩

end BMSZ.Theory.GoodIntegral.Actual
