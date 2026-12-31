import CombUnipotent.Theory.ActualIntegralAction

/-! # One plan for the positive form and the stabilizer cycle -/

noncomputable section

namespace BMSZ.Theory.GoodParabolic
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.Heisenberg
open Analysis (CompletedTensor Model pureTensor)
open scoped ContDiff
open _root_.ACResult _root_.ILS Orbit.MYD
open GoodDifferential

namespace Data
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
  [hVogan : Fact (LocalData.VoganOn D)] [hLinearModels : Fact (LocalData.LinearModelsOn D)] {M : Models}
  {b : Catalog D M} {r : M.Registered}
  (m : Data b r)
variable (k : Parameter) {Y : Action (M.G k.s k.z)}

/-- The positive form and the two averages use one registered plan,
one painting and the same final determinant. The cycle on the given
action is computed in the original real-form coordinates. -/
structure VerifiedCycles {t : Labels k.xs k.s k.z}
    (W : GoodIntegral.Actual (b.position k r) k.orbit t (GoodIntegral.label k m t) Y) : Prop where
  computed : GoodIntegral.Computed W
  plan : W.plan = m.registered.plan
  integrals : m.FinalCycles W.R.p W.R.e (GoodPacket.prediction k.orbit k.z t)
  cycle : FamilyBounds.Realized (b.realForm k).cover (bvCols k.xs (root k.s))
    ((b.position k r).pull Y) (GoodPacket.prediction k.orbit k.z t)

omit hNormalizedCenter hInducedSupport hClifford hATranslation hAFiltration hAFamilies hACartans
  hVogan hLinearModels hRegularCharacters hFamilyOrder hGeometricCut in
theorem matched_cycles (t : Labels k.xs k.s k.z)
    (i : Action.Match (M.rep k.s k.z (GoodIntegral.label k m t)) Y) :
    ∃ W : GoodIntegral.Actual (b.position k r) k.orbit t (GoodIntegral.label k m t) Y,
      m.VerifiedCycles k W := by
  obtain ⟨R,hp,he⟩ := GoodIntegral.at_cycle m.packetModel.packet k.orbit k.z t
  have hc := m.label_cycles k t
  let W : GoodIntegral.Actual (b.position k r) k.orbit t (GoodIntegral.label k m t) Y :=
    ⟨m.registered.plan,R,hp,he,hc.1,i⟩
  have hy := IntegralLabel.on_action (b.position k r)
    (T := M.tower r.stable) (C := b.charts r) (s := k.s) (z := k.z)
    (S := b.stage k) (Y := Y)
    (M := m.registered.plan) (y := GoodIntegral.label k m t)
    (p := W.R.p) (e := W.R.e)
    (v := (b.charts r).ac k.xs k.s k.z (GoodIntegral.label k m t))
    ⟨W.R,rfl,rfl⟩ (characterLaw_reset (m.registered.stages W.R.p)) i
  refine ⟨W,W.computed,rfl,?_,?_⟩
  · rw [W.paint,W.exponent,← hc.1]
    exact hc.2
  rw [← hc.1]
  exact FamilyBounds.realized _ hy

theorem classification_cycles
    (w : b.Wall r k) (hy : b.Special r k Y) :
    ∃! t : Labels k.xs k.s k.z,
      ∃ W : GoodIntegral.Actual (b.position k r) k.orbit t (GoodIntegral.label k m t) Y,
        m.VerifiedCycles k W := by
  obtain ⟨t,⟨W⟩,hu⟩ := GoodIntegral.special k m w hy
  exact ⟨t,m.matched_cycles k t W.iso,fun a h ↦ hu a ⟨h.choose⟩⟩

theorem theorem_2_1_cycles
    (cut : TwoSidedIdeal (b.stage k).R → Prop)
    (geo : b.Geometry r k cut) (w : Problems D k {x : M.A // b.Invariant r k cut x})
    (hy : Y ∈ (M.atlas k.s k.z).cw) (hs : Y.Simple)
    (hg : Genuine (b.stage k).native.defining ((b.position k r).pull Y))
    {δ : (b.stage k).R →ₐ[ℂ] Module.End ℂ Y.V}
    (e : InductionStep.Compatible (b.stage k).dirs ((b.position k r).pull Y) δ)
    (c : Infinitesimal δ (b.stage k).center.incl ((b.stage k).center.character k.xs))
    (hh : cut (Annihilator.ideal δ)) :
    ∃! t : Labels k.xs k.s k.z,
      ∃ W : GoodIntegral.Actual (b.position k r) k.orbit t (GoodIntegral.label k m t) Y,
        m.VerifiedCycles k W :=
  m.classification_cycles k (b.wall r k cut geo w)
    ((b.special_iff r k cut geo hy hs hg e (Catalog.category r m.groups.smooth)).mpr ⟨c,hh⟩)

end Data

end BMSZ.Theory.GoodParabolic
