import CombUnipotent.Theory.GoodIntegralActualByGroup
import CombUnipotent.Theory.GoodIntegralActualFamilies
import CombUnipotent.Theory.GoodIntegralGeneratedNative

/-! # From real character cycles of the constructed sections to classification -/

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
  [hSmoothVectors : Fact (LocalData.SmoothVectorsOn (scope b hAtlas t h (actualChoices b)))]

/-- The open orbit quotient and the smaller theta terms give good filtrations
on the prescribed family, without a separate support or filtration input. -/
theorem all_good (z : Available b hAtlas t h (actualChoices b)) :
    GoodAt b hAtlas t h (actualChoices b) z := by
  let F := actualChoices b
  let i := z.val
  let A := (forms b).stages.obj i.p.tail
  have hv : GoodDirections.Full A.toClassicalGroup A.dirs :=
    (lie b t).velocities _ _ (parameter i.p.tail).valid
  have hc : GoodGrowth.CompactTopology A :=
    GoodSobolev.topology_of_globalization ((lie b t).velocities.painted i.p.tail)
      (hSmoothVectors.out A ⟨_,i.p.tail,rfl⟩)
  exact NativeFiltration.all _ _ ((forms b).covers i.p.tail) ((forms b).cycles i.p.tail)
    hv hc z.prop

variable (c : CharacterCycles b hAtlas t h (actualChoices b))
  [hFamilySchmidVilonen : Fact (LocalData.FamilySchmidVilonenOn (familyList b hAtlas t h (actualChoices b) c))]
  [hTopWavefront : Fact (LocalData.TopWavefrontOn (familyList b hAtlas t h (actualChoices b) c))]

include c
theorem on_families (i : Index (forms b).stages) :
    CharacterInputs (base b hAtlas t h (actualChoices b) i) (actualChoices b i).u
      ((forms b).covers i.p.tail) ((forms b).cycles i.p.tail) :=
  family_inputs b hAtlas t h _ c (all_good b hAtlas t h) i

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
  [hPrimitive : Fact (LocalData.PrimitiveOn (scope b hAtlas t h (actualChoices b)))]

/-- Exactly one top character identity for each natural extension.
The classification uses the integral produced on these flags. -/
theorem by_families :
    let F := actualChoices b
    UpperHaar b ∧ (∀ i, LowerHaar (F i).problem) ∧ (∀ i, (F i).problem.Rallis) ∧
    (Assembly.of_all_characters b hAtlas t h F
      (on_families b hAtlas t h c)).Conclusion b hAtlas t h F :=
  by_characters b hAtlas t h (on_families b hAtlas t h c)

end BMSZ.Theory.GoodIntegral.Actual
