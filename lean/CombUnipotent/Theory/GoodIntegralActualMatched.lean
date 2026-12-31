import CombUnipotent.Theory.GoodIntegralActualExpansionApplication
import CombUnipotent.Theory.WavefrontFourierMatched
import CombUnipotent.Theory.GoodIntegralOscillatorLadderLower

/-! # Computing the exponents and the Fourier measures in the application -/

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

open OscillatorChoice.Rallis

/-- Only finite Howe theory on the smaller quaternionic rows.
At complex dimension two there is no nontrivial smaller source. -/
def SmallerFinite : Prop :=
  ∀ u : Tests b, ∀ i,
    let P := (standard b u i).problem
    ∀ hc : P.s = .Cstar, LowerFamily.Ordinary P hc

theorem smaller_iff : SmallerSimple b ↔ SmallerFinite b := by
  constructor
  · intro a u i P hc
    exact (LowerFamily.tests_iff_ordinary P hc).mp
      ((LowerFamily.tests_iff P hc).mpr (a u i hc))
  intro a u i P hc
  exact LowerFamily.simple_of_ordinary P hc (a u i hc)

theorem smaller_finite : SmallerFinite b :=
  (smaller_iff b).mp (smaller_simple b)

def omitExpansions (E : LocalData) : LocalData := {E with expansionModels := ∅}

theorem restore_matched {E : LocalData}
    (v : ∀ R ∈ E.expansionModels, R.Matched) : LocalData.ExpansionsOn E :=
  fun R hR ↦ R.of_matched (v R hR)

variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
    (c : CycleDataAt b hAtlas t h) (w : ClassicalAt b hAtlas t h)
    (r : FactorModels (ordinaryList b hAtlas t h c w))

variable {xs : DualPart} {s : Kind} {z : Signs} {q : DualOrbit xs (root s)}

def ordinaryInputs := omitExpansions (omitLengths (expansionList b hAtlas t h c w r))

theorem ordinary_empty :
    (ordinaryInputs b hAtlas t h c w r).expansionModels = ∅ ∧
    (ordinaryInputs b hAtlas t h c w r).scalarSeries = ∅ ∧
    (ordinaryInputs b hAtlas t h c w r).germs = ∅ := ⟨rfl,rfl,rfl⟩

variable [hr : Fact (LocalData.RegularTraceOn (factorList b hAtlas t h c w r))]
  (v : ∀ R ∈ flagGerms b hAtlas t h c w, R.Matched)

include r v in
theorem from_matched :
    Fact (LocalData.TopWavefrontOn (familyList b hAtlas t h (actualChoices b) c)) :=
  expansion_recover b hAtlas t h c w r (hx := ⟨restore_matched (E := expansionList b hAtlas t h c w r) v⟩)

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

theorem theorem_2_1_at_matched
    (hz : Counting.Form xs s z)
    (d : let _ := group_trace b hAtlas t h c w (realizeModels r)
         let _ := from_matched b hAtlas t h c w r v
         AtOrbit b hAtlas t h c q z) :
    let _ := group_trace b hAtlas t h c w (realizeModels r)
    let _ := from_matched b hAtlas t h c w r v
    Application b hAtlas t h c hz d := by
  let _ := group_trace b hAtlas t h c w (realizeModels r)
  let _ := from_matched b hAtlas t h c w r v
  exact theorem_2_1_at b hAtlas t h c hz d

end BMSZ.Theory.GoodIntegral.Actual
