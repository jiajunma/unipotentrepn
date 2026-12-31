import CombUnipotent.Theory.GoodIntegralActualCharacterInputs
import CombUnipotent.Theory.WavefrontKCoordinates

/-! # Theorem 2.1 at actual compact quotient normalizations -/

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

open WavefrontRow.Incidence.Germs

/-- The range and rank conditions used in the one-branch density calculation
hold at every flag which can occur in the induction. -/
theorem realized_entry (R : ScopedCharacter) (e : R ∈ flagGerms b hAtlas t h c w) :
    Realized R := by
  obtain ⟨i,f,rfl⟩ := e
  exact realized_germ b hAtlas t h (actualChoices b) c (ordinaryTests b hAtlas t h w).tests i f

/-- Only the separate germ limits and their ordinary group coordinates.
The comparison on the incidence variety is proved from these data. -/
def SingleAt := ∀ R ∈ flagGerms b hAtlas t h c w, Nonempty R.SingleLimits

theorem at_scale (a : SingleAt b hAtlas t h c w) (R : ScopedCharacter) (e : R ∈ flagGerms b hAtlas t h c w) :
    R.Matched := by
  have g := realized_entry b hAtlas t h c w R e
  exact R.matched_of_single g.positive g.dimension g.columns (a R e).some

abbrev noLimits (E : LocalData) : LocalData := { E with matchedModels := ∅ }

theorem single_restore {E : LocalData} (g : E.matchedModels = flagGerms b hAtlas t h c w)
    (l : SingleAt b hAtlas t h c w) : LocalData.MatchedLimitsOn E :=
  fun R hR ↦ at_scale b hAtlas t h c w l R (g ▸ hR)

abbrev singleInputs := noLimits (characterInputs b hAtlas t h c w r)

theorem single_domains :
    let E := singleInputs b hAtlas t h c w r
    E.principalGroups = ∅ ∧ E.scalarSeries = ∅ ∧
    E.matchedModels = ∅ ∧ E.expansionModels = ∅ ∧ E.germs = ∅ ∧ E.topFamilies = ∅ :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem single_recover (l : SingleAt b hAtlas t h c w) :
    Fact (LocalData.MatchedLimitsOn (finiteInputs b hAtlas t h c w r)) :=
  ⟨single_restore b hAtlas t h c w rfl l⟩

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
  [hi : Fact (LocalData.CharacterIndependentOn (characterInputs b hAtlas t h c w r))]

theorem theorem_2_1_by_single_limits
    (l : SingleAt b hAtlas t h c w)
    (hz : Counting.Form xs s z)
    (d : let _ := single_recover b hAtlas t h c w r l
         let chars : LocalData.CharacterIndependentOn D :=
           character_recover b hAtlas t h c w r hi.out
         let _ : Fact (LocalData.CharacterIndependentOn D) := ⟨chars⟩
         let _ := group_trace b hAtlas t h c w (realizeModels r)
         let _ := finite_recover b hAtlas t h c w r
         AtOrbit b hAtlas t h c q z) :
    let _ := single_recover b hAtlas t h c w r l
    let chars : LocalData.CharacterIndependentOn D := character_recover b hAtlas t h c w r hi.out
    let _ : Fact (LocalData.CharacterIndependentOn D) := ⟨chars⟩
    let _ := group_trace b hAtlas t h c w (realizeModels r)
    let _ := finite_recover b hAtlas t h c w r
    Application b hAtlas t h c hz d := by
  let _ := single_recover b hAtlas t h c w r l
  let chars : LocalData.CharacterIndependentOn D := character_recover b hAtlas t h c w r hi.out
  let _ : Fact (LocalData.CharacterIndependentOn D) := ⟨chars⟩
  let _ := group_trace b hAtlas t h c w (realizeModels r)
  let _ := finite_recover b hAtlas t h c w r
  exact theorem_2_1_at b hAtlas t h c hz d

end BMSZ.Theory.GoodIntegral.Actual
