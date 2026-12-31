import CombUnipotent.Theory.GoodDifferentialFamily

/-! # The good-parity theorem using only oscillator infinitesimal actions -/

noncomputable section

namespace BMSZ.Theory.GoodDifferential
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
  [hVogan : Fact (LocalData.VoganOn D)] [hLinearModels : Fact (LocalData.LinearModelsOn D)] {M : Models} (b : Catalog D M)
  (r : M.Registered)

/-- Global inputs on the real forms. None depends on a source
representation of a particular row. -/
structure Groups : Prop where
  smooth : b.Categories
  pairs : Catalog.Pairs M
  nonzero : GoodSingleton.Nonzero M
  constants : b.Constants

namespace Groups
variable {b r} (g : Groups b)

def Families (r : M.Registered) (g : Groups b) : Prop :=
  ∀ {xs : DualPart} {x : ℕ} (t : Paint (x :: xs)) (hd : 2 ≤ (b.stages.obj t).sig.dim),
    Nonempty (Family D (M.tensors r.stable) (b.coordinates r g.pairs)
      ((Catalog.category r g.smooth).continuous_neg (Catalog.components r g.smooth)) t hd)

variable (h : g.Families r) (k : Parameter)
include h

omit hCharacterAction hPrimitive hNormalizedCenter hInducedSupport hClifford hRegularCharacters
  hFamilyOrder hGeometricCut hATranslation hAFiltration hAFamilies hACartans hVogan hLinearModels
  in
theorem rows : GoodPrimitive.Data b r :=
  ⟨g.smooth,g.pairs,g.nonzero,g.constants,fun t ht ↦ Family.exists_iff.mp (h t ht)⟩

omit hNormalizedCenter hInducedSupport hATranslation hAFiltration hAFamilies hACartans hVogan
  hLinearModels hRegularCharacters hFamilyOrder hGeometricCut in
theorem row (w : b.Wall r k) : Paper.Row (GoodPrimitive.Data.scope b r) (b.Special r k)
    (Construction.count k.xs k.s k.z) :=
  (g.rows h).row k w

theorem unitary (cut : TwoSidedIdeal (b.stage k).R → Prop)
    (geo : b.Geometry r k cut) (w : Problems D k {x : M.A // b.Invariant r k cut x})
    {Y : Action (M.G k.s k.z)} (hy : Y ∈ (M.atlas k.s k.z).cw) (hs : Y.Simple)
    (hg : Genuine (b.stage k).native.defining ((b.position k r).pull Y))
    {δ : (b.stage k).R →ₐ[ℂ] Module.End ℂ Y.V}
    (e : InductionStep.Compatible (b.stage k).dirs ((b.position k r).pull Y) δ)
    (c : Infinitesimal δ (b.stage k).center.incl ((b.stage k).center.character k.xs))
    (hh : cut (Annihilator.ideal δ)) :
    UnitaryLift.Unitarizable Y :=
  Paper.theorem_2_1 (g.row h k (b.wall r k cut geo w))
    ((b.special_iff r k cut geo hy hs hg e (Catalog.category r g.smooth)).mpr ⟨c,hh⟩)

end Groups

end BMSZ.Theory.GoodDifferential
