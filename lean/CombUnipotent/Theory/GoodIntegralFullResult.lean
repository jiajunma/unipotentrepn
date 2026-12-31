import CombUnipotent.Theory.GoodIntegralFullSources

/-! # The fixed packet and its integral conclusions for the assembled rows -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Actual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower GoodCoinvariant GoodParameter GoodDifferential GoodOscillator
open Directional WavefrontRow
open scoped Classical ComplexConjugate

attribute [local instance] GoodCharacter.expanded_character GoodPrimitive.expanded_primitive

variable {D : LocalData} {M : Models} (b : Catalog D M) (hAtlas : OscillatorChoice.SmoothAtlas b)

variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
  (F : Choices (forms b).stages)

variable [hCharacterAction : Fact (LocalData.CharacterActionOn (scope b hAtlas t h F))]
  [hPrimitive : Fact (LocalData.PrimitiveOn (scope b hAtlas t h F))]
  [hNormalizedCenter : Fact (LocalData.NormalizedCenterOn (scope b hAtlas t h F))]
  [hInducedSupport : Fact (LocalData.InducedSupportOn (scope b hAtlas t h F))]
  [hClifford : Fact (LocalData.CliffordOn (scope b hAtlas t h F))]
  [hRegularCharacters : Fact (LocalData.RegularCharactersOn (scope b hAtlas t h F))]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn (scope b hAtlas t h F))]
  [hGeometricCut : Fact (LocalData.GeometricCutOn (scope b hAtlas t h F))]
  [hATranslation : Fact (LocalData.ATranslationOn (scope b hAtlas t h F))]
  [hAFiltration : Fact (LocalData.AFiltrationOn (scope b hAtlas t h F))]
  [hAFamilies : Fact (LocalData.AFamiliesOn (scope b hAtlas t h F))]
  [hACartans : Fact (LocalData.ACartansOn (scope b hAtlas t h F))]
  [hVogan : Fact (LocalData.VoganOn (scope b hAtlas t h F))]
  [hLinearModels : Fact (LocalData.LinearModelsOn (scope b hAtlas t h F))]
  [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn (scope b hAtlas t h F))]
  [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn (scope b hAtlas t h F))]
  [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn (scope b hAtlas t h F))]
  [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn (scope b hAtlas t h F))]
  [hNormalizedTrace : Fact (LocalData.NormalizedTraceOn (scope b hAtlas t h F))]

  [hSmoothVectors : Fact (LocalData.SmoothVectorsOn (scope b hAtlas t h F))]

open GoodSiegel _root_.ACResult

/-- The integral assertions precede the choice of a classification
row. The packet and the action then use this same plan. -/
def Assembly.Conclusion (e : Assembly b hAtlas t h F) : Prop :=
  let v := e.fixed b hAtlas t h F
  let R := v.siegel.parabolic.registered.plan
  FixedFlags v.siegel ∧ v.siegel.IntegralCycles R ∧
  ∀ {xs : DualPart} {s : Kind} {z : Signs} {q : DualOrbit xs (root s)}
    (w : GoodSiegel.Row v.siegel q z) (hz : Counting.Form xs s z),
    let L := fun i ↦ IntegralAt (M := OscillatorChoice.models b) (b := output b hAtlas t h F)
      w R (fromPieri q z i)
    Finite (Paper.Classes (Special (underlying b) q hz)) ∧
    Construction.count? xs s z = some (Nat.card (Paper.Classes (Special (underlying b) q hz))) ∧
    Classifies (Special (underlying b) q hz) L ∧
    ∀ {Y : Action (M.G s z)}, Y ∈ (M.atlas s z).cw → Y.Simple →
      Genuine (GoodSiegel.group b q hz).base.native.defining (GoodSiegel.action b q hz Y) →
      ∀ {H : Type} [_root_.Group H] (A : (GoodSiegel.group b q hz).F.Action H)
        {I : TwoSidedIdeal (GoodSiegel.group b q hz).R},
        Maximal (A.Admissible (GoodSiegel.evaluation b q hz)) I →
      ∀ {δ : (GoodSiegel.group b q hz).R →ₐ[ℂ] Module.End ℂ Y.V},
        InductionStep.Compatible (GoodSiegel.group b q hz).dirs (GoodSiegel.action b q hz Y) δ →
        I ≤ Annihilator.ideal δ → (∃! i, L i Y) ∧ UnitaryLift.Unitarizable Y

omit hNormalizedCenter hInducedSupport hATranslation hAFiltration hAFamilies hACartans hVogan
  hLinearModels hCharacterIndependent hCharacterAdditive hNormalizedTrace in
/-- On the earlier domain this is definitionally the same statement. -/
theorem Assembly.compatible (e : Comparisons b hAtlas t h F) :
    (e.assembly b hAtlas t h F).Conclusion b hAtlas t h F ↔ Result b hAtlas t h F e := Iff.rfl

set_option maxHeartbeats 1700000 in
theorem Assembly.result (e : Assembly b hAtlas t h F) : e.Conclusion b hAtlas t h F := by
  let v := e.fixed b hAtlas t h F
  refine ⟨v.all_flags,v.integrals,?_⟩
  intro xs s z q w hz
  obtain ⟨_,_,h₃,h₄,h₅⟩ := v.packet w hz
  refine ⟨h₃,h₄,h₅,?_⟩
  intro Y hy hs hg H _ A I hm δ hc hi
  have hd := GoodSiegel.unique (M := OscillatorChoice.models b) (b := output b hAtlas t h F)
    (a := v.siegel.groups.smooth) (hY := hy) (q := q) (hz := hz) hc
  rw [hd] at hi
  exact (v.theorem_2_1 w hz).2.2.2.2.2 hy hs hg A hm hi

end BMSZ.Theory.GoodIntegral.Actual
