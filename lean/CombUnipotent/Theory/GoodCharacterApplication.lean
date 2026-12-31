import CombUnipotent.Theory.GoodCharacterRows

/-! # The original translation wall and the good-parity theorem -/

noncomputable section

namespace BMSZ.Theory.GoodCharacter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter GoodSingleton
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalSpace.PolarOrbit
open _root_.ACResult _root_.ILS Orbit.MYD

namespace Data

attribute [local instance] expanded_character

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
  {b : Catalog D M} {r : M.Registered} (m : Data b r) (k : Parameter)

/-- The selected label is a representation of the original group. -/
def label : Labels k.xs k.s k.z → M.A := m.rows.label k

include m

omit hNormalizedCenter hInducedSupport hClifford hATranslation hAFiltration hAFamilies hACartans
  hVogan hLinearModels in
theorem member (t : Labels k.xs k.s k.z) :
    b.Special r k (M.rep k.s k.z (m.label k t)) ∧
    UnitaryLift.Unitarizable (M.rep k.s k.z (m.label k t)) ∧
    (b.charts r).ac k.xs k.s k.z (m.label k t) = GoodPacket.prediction k.orbit k.z t :=
  m.rows.member k t

omit hNormalizedCenter hInducedSupport hATranslation hAFiltration hAFamilies hACartans hVogan
  hLinearModels hRegularCharacters hFamilyOrder hGeometricCut in
theorem row (w : b.Wall r k) :
    Paper.Row ((catalog b).scopeData r) (b.Special r k)
      (Construction.count k.xs k.s k.z) :=
  m.rows.row k w

omit hNormalizedCenter hInducedSupport hATranslation hAFiltration hAFamilies hACartans hVogan
  hLinearModels in
theorem bijective (w : b.Wall r k) :
    Function.Bijective (fun t : Labels k.xs k.s k.z ↦
      Quotient.mk (Paper.iso (b.Special r k)) ⟨M.rep k.s k.z (m.label k t),(m.member k t).1⟩) :=
  m.rows.bijective k w

theorem unitary (cut : TwoSidedIdeal (b.stage k).R → Prop)
    (g : b.Geometry r k cut) (w : Problems D k {x : M.A // b.Invariant r k cut x})
    {Y : Action (M.G k.s k.z)} (hy : Y ∈ (M.atlas k.s k.z).cw) (hs : Y.Simple)
    (hg : Genuine (b.stage k).native.defining ((b.position k r).pull Y))
    {d : (b.stage k).R →ₐ[ℂ] Module.End ℂ Y.V}
    (e : Compatible (b.stage k).dirs ((b.position k r).pull Y) d)
    (c : Infinitesimal d (b.stage k).center.incl ((b.stage k).center.character k.xs))
    (h : cut (Annihilator.ideal d)) :
    UnitaryLift.Unitarizable Y :=
  m.rows.unitary k cut g w hy hs hg e c h

end Data

end BMSZ.Theory.GoodCharacter
