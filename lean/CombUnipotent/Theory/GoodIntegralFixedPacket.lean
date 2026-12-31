import CombUnipotent.Theory.GoodIntegralFixedAt

/-! # Pieri classification with a wavefront calculation on a single predecessor -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.Heisenberg
open Analysis (CompletedTensor Model pureTensor)
open scoped ContDiff
open _root_.ACResult _root_.ILS Orbit.MYD
open GoodDifferential

open GoodIntegral

namespace GoodIntegral
open Directional WavefrontRow

attribute [local instance] GoodCharacter.expanded_character GoodPrimitive.expanded_primitive

variable {D : LocalData} [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)]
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

  [hSmoothVectors : Fact (LocalData.SmoothVectorsOn D)] {M : Models}
  {b : Catalog D M} {r : M.Registered}

open GoodOscillator GoodSiegel
namespace FixedData

variable {t : LieModels b} (v : FixedData b r t)
  {xs : DualPart} {s : Kind} {z : Signs}
  {q : DualOrbit xs (root s)} (w : GoodSiegel.Row v.siegel q z)
  (hz : Counting.Form xs s z)

omit hNormalizedCenter hInducedSupport hATranslation hAFiltration hAFamilies hACartans hVogan
  hLinearModels hCharacterIndependent hCharacterAdditive hNormalizedTrace in
theorem on_plan (i : Induced q z) :
    IntegralAt w v.siegel.parabolic.registered.plan i = w.integral i := by
  funext Y
  exact propext ((integral_at_iff w _ i Y).trans (and_iff_right rfl))

theorem packet :
    FixedFlags v.siegel ∧ v.siegel.IntegralCycles v.siegel.parabolic.registered.plan ∧
    Finite (Paper.Classes (Special b q hz)) ∧
    Construction.count? xs s z = some (Nat.card (Paper.Classes (Special b q hz))) ∧
    Classifies (Special b q hz)
      (fun x ↦ IntegralAt w v.siegel.parabolic.registered.plan (fromPieri q z x)) := by
  refine ⟨v.all_flags,v.integrals,?_⟩
  simp only [v.on_plan w]
  exact w.packet hz

/-- This tests the ideal at (2.2) on the given smooth action. Each
label uses the fixed history, also inside the outer compact integral. -/
theorem theorem_2_1 :
    FixedFlags v.siegel ∧ v.siegel.IntegralCycles v.siegel.parabolic.registered.plan ∧
    Finite (Paper.Classes (Special b q hz)) ∧
    Construction.count? xs s z = some (Nat.card (Paper.Classes (Special b q hz))) ∧
    Classifies (Special b q hz)
      (fun x ↦ IntegralAt w v.siegel.parabolic.registered.plan (fromPieri q z x)) ∧
    ∀ {Y : Action (M.G s z)} (hy : Y ∈ (M.atlas s z).cw), Y.Simple →
      Genuine (group b q hz).base.native.defining (GoodSiegel.action b q hz Y) →
      ∀ {H : Type} [_root_.Group H] (A : (group b q hz).F.Action H)
        {I : TwoSidedIdeal (group b q hz).R}, Maximal (A.Admissible (evaluation b q hz)) I →
        I ≤ Annihilator.ideal (differential q hz v.siegel.groups.smooth hy) →
        (∃! i : Pieri.Indices q z .I × Fin (twists (Counting.good xs s) s),
          IntegralAt w v.siegel.parabolic.registered.plan (fromPieri q z i) Y) ∧
        UnitaryLift.Unitarizable Y := by
  obtain ⟨a,b',c,d',e⟩ := v.packet w hz
  refine ⟨a,b',c,d',e,?_⟩
  intro Y hy hs hg H hH A I hI h
  simp only [v.on_plan w]
  exact w.theorem_2_1_at_ideal hz hy hs hg A hI h

end FixedData

end GoodIntegral
end BMSZ.Theory
