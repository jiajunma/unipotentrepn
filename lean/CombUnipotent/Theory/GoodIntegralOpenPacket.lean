import CombUnipotent.Theory.GoodIntegralNativeReadings
import CombUnipotent.Theory.SiegelPaperTheorem

/-! # Canonical section comparisons throughout the integral plan -/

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
  (d : GoodSiegel.Data b r)

/-- A single flag on each nontrivial doubled row works simultaneously
for all natural parameters and smaller section realizations. -/
def AllFlags : Prop :=
  ∀ {x : ℕ} {xs : DualPart} (p : Paint (x :: xs)) (hd : 2 ≤ (b.stages.obj p).sig.dim),
    ∃ (m : GoodParabolic.Base D (M.tensors r.stable) (b.coordinates r d.groups.pairs)
          ((Catalog.category r d.groups.smooth).continuous_neg (Catalog.components r d.groups.smooth))
          p hd)
      (k : _) (u : m.Z.family.Coordinates k)
      (g : OpenCells m u) (a : Representatives m (nativeFactors m u)), OnFlag d p hd m u g a

open GoodOscillator
namespace OpenData

variable {t : LieModels b} (v : OpenData b r t)

omit hNormalizedCenter hInducedSupport hClifford hRegularCharacters hFamilyOrder hGeometricCut
  hATranslation hAFiltration hAFamilies hACartans hVogan hLinearModels hCharacterIndependent
  hCharacterAdditive hNormalizedTrace in
theorem all_flags : AllFlags v.siegel := by
  intro x xs p hd
  obtain ⟨m,h,k,u,a⟩ := v.charts p hd
  let w := m.base (t.model p) (t.model p.tail) (t.hc p.tail) h
  have g := open_cells w u
  exact ⟨w,k,u,g,a,Compared.on_chart v.siegel p hd w u g a⟩

open GoodSiegel

variable {xs : DualPart} {s : Kind} {z : Signs}
  {q : DualOrbit xs (root s)} (w : GoodSiegel.Row v.siegel q z)
  (hz : Counting.Form xs s z)

theorem packet :
    AllFlags v.siegel ∧ v.siegel.Integrals v.siegel.parabolic.registered.plan ∧
    Finite (Paper.Classes (Special b q hz)) ∧
    Construction.count? xs s z = some (Nat.card (Paper.Classes (Special b q hz))) ∧
    Classifies (Special b q hz) (fun x ↦ w.integral (fromPieri q z x)) :=
  ⟨v.all_flags,v.integrals,w.packet hz⟩

/-- JAMS Theorem 2.1 in the supplied good, mixed or empty row of the
six classical families, with the integral witnesses and cycle readings
on the constructed flag models. The admissible ideal uses (2.2). -/
theorem theorem_2_1 :
    AllFlags v.siegel ∧ v.siegel.Integrals v.siegel.parabolic.registered.plan ∧
    Finite (Paper.Classes (Special b q hz)) ∧
    Construction.count? xs s z = some (Nat.card (Paper.Classes (Special b q hz))) ∧
    Classifies (Special b q hz) (fun x ↦ w.integral (fromPieri q z x)) ∧
    ∀ {Y : Action (M.G s z)} (hy : Y ∈ (M.atlas s z).cw), Y.Simple →
      Genuine (group b q hz).base.native.defining (GoodSiegel.action b q hz Y) →
      ∀ {H : Type} [_root_.Group H] (A : (group b q hz).F.Action H)
        {I : TwoSidedIdeal (group b q hz).R}, Maximal (A.Admissible (evaluation b q hz)) I →
        I ≤ Annihilator.ideal (differential q hz v.siegel.groups.smooth hy) →
        (∃! i : Pieri.Indices q z .I × Fin (twists (Counting.good xs s) s),
          w.integral (fromPieri q z i) Y) ∧ UnitaryLift.Unitarizable Y := by
  obtain ⟨a,b',c,d',e⟩ := v.packet w hz
  refine ⟨a,b',c,d',e,?_⟩
  intro Y hy hs hg H hH A I hI h
  exact w.theorem_2_1_at_ideal hz hy hs hg A hI h

end OpenData
end GoodIntegral
end BMSZ.Theory
