import CombUnipotent.Theory.MixedIntegralConclusion

/-! # The excluded signature requires neither an opposite orbit nor an inducing flag -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Actual.MixedRows
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower GoodCoinvariant GoodParameter GoodDifferential GoodOscillator
open Directional WavefrontRow
open scoped Classical ComplexConjugate

attribute [local instance] GoodCharacter.expanded_character GoodPrimitive.expanded_primitive

variable {D : LocalData} {M : Models} (b : Catalog D M) (hAtlas : OscillatorChoice.SmoothAtlas b)

open GoodSiegel _root_.ACResult
open MixedParameter (Key)

variable (k : Key)

theorem not_exceptional (hn : ¬Fits k.xs k.s k.z) : ¬Exceptional k.xs k.s := by
  intro he
  exact hn (fits_balanced k.orbit k.form (by rw [he.1]; rfl))

variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v)) (F : Choices (forms b).stages)
    [hCharacterAction : Fact (LocalData.CharacterActionOn (scope b hAtlas t h F))]
  [hPrimitive : Fact (LocalData.PrimitiveOn (scope b hAtlas t h F))]
  [hClifford : Fact (LocalData.CliffordOn (scope b hAtlas t h F))]
  [hRegularCharacters : Fact (LocalData.RegularCharactersOn (scope b hAtlas t h F))]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn (scope b hAtlas t h F))]
  [hGeometricCut : Fact (LocalData.GeometricCutOn (scope b hAtlas t h F))]
  [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn (scope b hAtlas t h F))]
  [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn (scope b hAtlas t h F))]

  [hSmoothVectors : Fact (LocalData.SmoothVectorsOn (scope b hAtlas t h F))]
    (e : Assembly b hAtlas t h F) (f : Key → Bool)

def Exterior : Prop :=
  MixedParameter.Boundary (MixedParameter.scope (output b hAtlas t h F) (registered b hAtlas)) k
    ((MixedParameter.charts (output b hAtlas t h F) (registered b hAtlas) f).Unip k.xs k.s k.z)

def EmptyAt : Prop :=
  let P := Special (underlying b) k.orbit k.form
  IsEmpty (Paper.Classes P) ∧ Construction.count? k.xs k.s k.z = some 0 ∧
  (∀ Y, ¬P Y) ∧
  ∀ {Y : Action (M.G k.s k.z)}, Y ∈ (M.atlas k.s k.z).cw → Y.Simple →
    Genuine (GoodSiegel.group b k.orbit k.form).base.native.defining
      (GoodSiegel.action b k.orbit k.form Y) →
    ∀ {H : Type} [_root_.Group H] (A : (GoodSiegel.group b k.orbit k.form).F.Action H)
      {I : TwoSidedIdeal (GoodSiegel.group b k.orbit k.form).R},
      Maximal (A.Admissible (GoodSiegel.evaluation b k.orbit k.form)) I →
    ∀ {δ : (GoodSiegel.group b k.orbit k.form).R →ₐ[ℂ] Module.End ℂ Y.V},
      InductionStep.Compatible (GoodSiegel.group b k.orbit k.form).dirs
        (GoodSiegel.action b k.orbit k.form Y) δ → ¬I ≤ Annihilator.ideal δ

set_option maxHeartbeats 1800000 in
theorem outside (a : e.Conclusion b hAtlas t h F) (hn : ¬Fits k.xs k.s k.z)
    (d : Exterior b hAtlas k t h F f) : EmptyAt b k := by
  let v := (e.fixed b hAtlas t h F).siegel
  let j := GoodSiegel.Row.outside (m := v) k (f := f) hn
    (fun he ↦ (not_exceptional k hn he).elim) d
  have g := a.2.2 j k.form
  dsimp only at g
  have h0 : IsEmpty (Induced k.orbit k.z) := by
    rw [Induced,ite_eq_right hn]
    infer_instance
  have ho : IsEmpty (IndexAt k) := ⟨fun i ↦ h0.false (fromPieri k.orbit k.z i)⟩
  obtain ⟨u,hu⟩ := g.2.2.1.1
  refine ⟨⟨fun v ↦ ho.false (u.symm v)⟩,d.missing hn |>.2,
    fun _ hy ↦ ho.false (g.2.2.1.realizes hy).1.exists.choose,?_⟩
  intro Y hy hs hg H _ A I hm δ hc hi
  exact ho.false (g.2.2.2 hy hs hg A hm hc hi).1.exists.choose

end BMSZ.Theory.GoodIntegral.Actual.MixedRows
