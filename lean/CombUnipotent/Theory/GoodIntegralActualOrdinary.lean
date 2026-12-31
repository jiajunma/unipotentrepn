import CombUnipotent.Theory.GoodIntegralActualRegularApplication
import CombUnipotent.Theory.WavefrontColumnTestSystems
import CombUnipotent.Theory.ParabolicTraceList

/-! # The measured theorem with no normalized induction character hypotheses -/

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

variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))

/-- Test data for the actual flags consist of two ordinary character
theories and a measure on the radical. -/
abbrev ClassicalAt :=
  ClassicalSystems b hAtlas t h (actualChoices b)

variable (c : CycleDataAt b hAtlas t h) (w : ClassicalAt b hAtlas t h)

def ordinaryTests : CharacterTests b hAtlas t h where
  tests := ClassicalSystems.tests w
  averages := ClassicalSystems.convention w

abbrev ordinaryList : LocalData := regularList b hAtlas t h c (ordinaryTests b hAtlas t h w)

open CharacterSpace.Parabolic
variable (r : Realizations (ordinaryList b hAtlas t h c w))

/-- Replace all remaining ambient trace comparisons, including those
for mixed parabolic induction and standard presentations. -/
abbrev groupList : LocalData := onGroups (ordinaryList b hAtlas t h c w) r

theorem groupList_domains :
    (∀ L G : Type, ∀ [_root_.Group L] [_root_.Group G],
      (groupList b hAtlas t h c w r).traceModels L G = ∅) ∧
    (groupList b hAtlas t h c w r).topFamilies = ∅ ∧
    (groupList b hAtlas t h c w r).nuclearModels = ∅ ∧
    (groupList b hAtlas t h c w r).kernelProblems = ∅ :=
  ⟨fun _ _ _ _ ↦ rfl,rfl,rfl,rfl⟩

variable [hr : Fact (LocalData.RegularTraceOn (groupList b hAtlas t h c w r))]

include c w r in
theorem group_trace : Fact (LocalData.NormalizedTraceOn D) :=
  ⟨CharacterSpace.Parabolic.recover (ordinaryList b hAtlas t h c w) r hr.out⟩

variable [ha : Fact (LocalData.AsymptoticsOn (ordinaryList b hAtlas t h c w))]

include w r in
theorem group_recover :
    Fact (LocalData.TopWavefrontOn (familyList b hAtlas t h (actualChoices b) c)) :=
  regular_recover b hAtlas t h c (ordinaryTests b hAtlas t h w)
    (tr := group_trace b hAtlas t h c w r) (hAsymptotics := ha)
    (hRegularTrace := ⟨((onGroups_iff (ordinaryList b hAtlas t h c w) r).mp hr.out).1⟩)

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

theorem theorem_2_1_mixed_groups :
    let _ := group_trace b hAtlas t h c w r
    let _ := group_recover b hAtlas t h c w r
    MixedRows.Conclusion b hAtlas t h c := by
  let _ := group_trace b hAtlas t h c w r
  let _ := group_recover b hAtlas t h c w r
  exact MixedRows.theorem_2_1_mixed b hAtlas t h c

variable {xs : DualPart} {s : Kind} {z : Signs} {q : DualOrbit xs (root s)}

theorem theorem_2_1_at_groups
    (hz : Counting.Form xs s z)
    (d : let _ := group_trace b hAtlas t h c w r
         let _ := group_recover b hAtlas t h c w r
         AtOrbit b hAtlas t h c q z) :
    let _ := group_trace b hAtlas t h c w r
    let _ := group_recover b hAtlas t h c w r
    Application b hAtlas t h c hz d := by
  let _ := group_trace b hAtlas t h c w r
  let _ := group_recover b hAtlas t h c w r
  exact theorem_2_1_at b hAtlas t h c hz d

end BMSZ.Theory.GoodIntegral.Actual
