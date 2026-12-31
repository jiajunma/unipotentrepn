import CombUnipotent.Theory.GoodIntegralActualGoodMetric

/-! # Direct application of the integral comparison to the given good parameter -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Actual.GoodRows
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
    (e : Assembly b hAtlas t h F) (k : Parameter)

/-- No choice of a row or an additional induction chart is required. -/
def ResultAt : Prop :=
  let d := (e.fixed b hAtlas t h F).siegel
  let P := Special (underlying b) k.orbit.dualOrbit k.form
  let L := Realizes d k
  FixedFlags d ∧ d.IntegralCycles d.parabolic.registered.plan ∧
  Finite (Paper.Classes P) ∧
  Construction.count? k.xs k.s k.z = some (Nat.card (Paper.Classes P)) ∧
  Classifies P L ∧
  (∀ Y, P Y → (∃! i, L i Y) ∧ UnitaryLift.Unitarizable Y) ∧
  ∀ {Y : Action (M.G k.s k.z)}, Y ∈ (M.atlas k.s k.z).cw → Y.Simple →
    Genuine (b.realForm k).base.native.defining (GoodSiegel.action b k.orbit.dualOrbit k.form Y) →
    ∀ {H : Type} [_root_.Group H] (A : (b.realForm k).F.Action H)
      {I : TwoSidedIdeal (b.realForm k).R}, Maximal (A.Admissible (b.character k)) I →
    ∀ {δ : (b.realForm k).R →ₐ[ℂ] Module.End ℂ Y.V},
      InductionStep.Compatible (b.realForm k).dirs (GoodSiegel.action b k.orbit.dualOrbit k.form Y) δ →
      I ≤ Annihilator.ideal δ → (∃! i, L i Y) ∧ UnitaryLift.Unitarizable Y

omit hCharacterAction hPrimitive hClifford hRegularCharacters hFamilyOrder hGeometricCut
  hSchmidVilonen hWavefrontInduction hSmoothVectors in
set_option maxHeartbeats 2400000 in
theorem out_wall (p : (forms b).Wall (registered b hAtlas) k) :
    (output b hAtlas t h F).Wall (registered b hAtlas) k := by
  obtain ⟨cut,g,u⟩ := p
  exact ⟨cut,g,u⟩

set_option maxHeartbeats 2000000 in
theorem specialize (a : e.Conclusion b hAtlas t h F) (p : (forms b).Wall (registered b hAtlas) k) :
    ResultAt b hAtlas t h F e k := by
  let d := (e.fixed b hAtlas t h F).siegel
  let w := out_wall b hAtlas t h F k p
  let j := GoodSiegel.Row.good (m := d) k w
  let R := d.parabolic.registered.plan
  have he : (fun i ↦ IntegralAt j R (fromPieri k.orbit.dualOrbit k.z i)) = Realizes d k :=
    funext fun i ↦ funext fun Y ↦ propext (realizes_iff d k w i Y).symm
  obtain ⟨f,g,z⟩ := a
  have u := z j k.form
  dsimp only at u
  rw [he] at u
  refine ⟨f,g,u.1,u.2.1,u.2.2.1,fun _ hy ↦ u.2.2.1.realizes hy,?_⟩
  intro Y hy hs hg H _ A I hm δ hc hi
  have uy := u.2.2.2 hy hs hg A hm hc hi
  obtain ⟨⟨i,hi,hu⟩,hy'⟩ := uy
  exact ⟨⟨i,(realizes_iff d k w i Y).mpr hi,
    fun j hj ↦ hu j ((realizes_iff d k w j Y).mp hj)⟩,hy'⟩

end BMSZ.Theory.GoodIntegral.Actual.GoodRows
