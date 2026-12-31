import CombUnipotent.Theory.GoodIntegralActualCases

/-! # A single measured classification for the original orbit, group and character -/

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

open GoodSiegel _root_.ACResult
open MixedParameter (Key)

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
    (e : Assembly b hAtlas t h F)
    {xs : DualPart} {s : Kind} {z : Signs} {q : DualOrbit xs (root s)}
    (hz : Counting.Form xs s z) (d : ParameterData b hAtlas t h F e q z)

/-- The classifying relation includes the integral witnesses of the
corresponding branch, at the same flags and with the same lift plan. -/
def AtParameter : Prop :=
  let m := (e.fixed b hAtlas t h F).siegel
  let P := Special (underlying b) q hz
  let L := d.Realizes
  FixedFlags m ∧ m.IntegralCycles m.parabolic.registered.plan ∧
  Finite (Paper.Classes P) ∧
  Construction.count? xs s z = some (Nat.card (Paper.Classes P)) ∧
  Classifies P L ∧
  (∀ Y, P Y → (∃! i, L i Y) ∧ UnitaryLift.Unitarizable Y) ∧
  (¬Fits xs s z → IsEmpty (Paper.Classes P) ∧ Construction.count? xs s z = some 0) ∧
  ∀ {Y : Action (M.G s z)}, Y ∈ (M.atlas s z).cw → Y.Simple →
    Genuine (GoodSiegel.group b q hz).base.native.defining
      (GoodSiegel.action b q hz Y) →
    ∀ {H : Type} [_root_.Group H] (A : (GoodSiegel.group b q hz).F.Action H)
      {I : TwoSidedIdeal (GoodSiegel.group b q hz).R},
      Maximal (A.Admissible (GoodSiegel.evaluation b q hz)) I →
    ∀ {δ : (GoodSiegel.group b q hz).R →ₐ[ℂ] Module.End ℂ Y.V},
      InductionStep.Compatible (GoodSiegel.group b q hz).dirs
        (GoodSiegel.action b q hz Y) δ →
      I ≤ Annihilator.ideal δ → (∃! i, L i Y) ∧ UnitaryLift.Unitarizable Y

set_option maxHeartbeats 2000000 in
theorem at_parameter (a : e.Conclusion b hAtlas t h F) : AtParameter b hAtlas t h F e hz d := by
  let R := (e.fixed b hAtlas t h F).siegel.parabolic.registered.plan
  have he : (fun i ↦ IntegralAt d.row R (fromPieri q z i)) = d.Realizes :=
    funext fun i ↦ funext fun Y ↦ propext (d.realizes_iff i Y).symm
  obtain ⟨f,g,v⟩ := a
  have u := v d.row hz
  dsimp only at u
  rw [he] at u
  refine ⟨f,g,u.1,u.2.1,u.2.2.1,fun _ hy ↦ u.2.2.1.realizes hy,?_,?_⟩
  · intro hn
    have h0 : IsEmpty (Induced q z) := by
      rw [Induced,ite_eq_right hn]
      infer_instance
    obtain ⟨l,_⟩ := u.2.2.1.1
    exact ⟨⟨fun v ↦ h0.false (fromPieri q z (l.symm v))⟩,
      Construction.count?_spec.mpr ⟨q,hz,by simp⟩⟩
  intro Y hy hs hg H _ A I hm δ hc hi
  obtain ⟨⟨i,hi,hu⟩,hy'⟩ := u.2.2.2 hy hs hg A hm hc hi
  exact ⟨⟨i,(d.realizes_iff i Y).mpr hi,
    fun j hj ↦ hu j ((d.realizes_iff j Y).mp hj)⟩,hy'⟩

end BMSZ.Theory.GoodIntegral.Actual
