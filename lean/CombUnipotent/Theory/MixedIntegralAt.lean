import CombUnipotent.Theory.MixedIntegralInput
import CombUnipotent.Theory.GoodIntegralActualGoodAt

/-! # Measured induction, counting and uniqueness on a mixed parameter -/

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
    (e : Assembly b hAtlas t h F) (k : Key)

/-- The exact counted set and the integral formula on the actual action.
The unique label uses the Pieri indices before transport to the flag. -/
def ResultAt (d : Input (e.fixed b hAtlas t h F).siegel k) : Prop :=
  let m := (e.fixed b hAtlas t h F).siegel
  let P := Special (underlying b) k.orbit k.form
  let L := d.Realizes
  FixedFlags m ∧ m.IntegralCycles m.parabolic.registered.plan ∧
  Finite (Paper.Classes P) ∧
  Construction.count? k.xs k.s k.z = some (Nat.card (Paper.Classes P)) ∧
  Classifies P L ∧
  (∀ Y, P Y → (∃! i, L i Y) ∧ UnitaryLift.Unitarizable Y) ∧
  ∀ {Y : Action (M.G k.s k.z)}, Y ∈ (M.atlas k.s k.z).cw → Y.Simple →
    Genuine (GoodSiegel.group b k.orbit k.form).base.native.defining
      (GoodSiegel.action b k.orbit k.form Y) →
    ∀ {H : Type} [_root_.Group H] (A : (GoodSiegel.group b k.orbit k.form).F.Action H)
      {I : TwoSidedIdeal (GoodSiegel.group b k.orbit k.form).R},
      Maximal (A.Admissible (GoodSiegel.evaluation b k.orbit k.form)) I →
    ∀ {δ : (GoodSiegel.group b k.orbit k.form).R →ₐ[ℂ] Module.End ℂ Y.V},
      InductionStep.Compatible (GoodSiegel.group b k.orbit k.form).dirs
        (GoodSiegel.action b k.orbit k.form Y) δ →
      I ≤ Annihilator.ideal δ → (∃! i, L i Y) ∧ UnitaryLift.Unitarizable Y

set_option maxHeartbeats 2200000 in
theorem specialize (a : e.Conclusion b hAtlas t h F) (d : Input (e.fixed b hAtlas t h F).siegel k) :
    ResultAt b hAtlas t h F e k d := by
  let m := (e.fixed b hAtlas t h F).siegel
  let R := m.parabolic.registered.plan
  have he : (fun i ↦ IntegralAt d.row R (fromPieri k.orbit k.z i)) = d.Realizes :=
    funext fun i ↦ funext fun Y ↦ propext (d.realizes_iff i Y).symm
  obtain ⟨f,g,z⟩ := a
  have u := z d.row k.form
  dsimp only at u
  rw [he] at u
  refine ⟨f,g,u.1,u.2.1,u.2.2.1,fun _ hy ↦ u.2.2.1.realizes hy,?_⟩
  intro Y hy hs hg H _ A I hm δ hc hi
  obtain ⟨⟨i,hi,hu⟩,hy'⟩ := u.2.2.2 hy hs hg A hm hc hi
  exact ⟨⟨i,(d.realizes_iff i Y).mpr hi,
    fun j hj ↦ hu j ((d.realizes_iff j Y).mp hj)⟩,hy'⟩

end BMSZ.Theory.GoodIntegral.Actual.MixedRows
