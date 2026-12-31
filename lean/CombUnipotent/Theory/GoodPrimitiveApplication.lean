import CombUnipotent.Theory.GoodPrimitiveScope

/-! # The good-parity rows without any small-frame input -/

noncomputable section

namespace BMSZ.Theory.GoodPrimitive
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalSpace ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open _root_.ACResult _root_.ILS Orbit.MYD
open GoodOrigin GoodFibre
open Annihilator
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal

attribute [local instance] expanded_primitive

attribute [local instance] GoodCharacter.expanded_character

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
  (b : Catalog D M) (r : M.Registered)

/-- The only remaining families are genuinely doubled, beginning
in defining dimension two. -/
structure Data : Prop where
  smooth : b.Categories
  pairs : Catalog.Pairs M
  nonzero : GoodSingleton.Nonzero M
  constants : b.Constants
  doubled : ∀ {xs : DualPart} {x : ℕ} (t : Paint (x :: xs)) (hd : 2 ≤ (b.stages.obj t).sig.dim),
    Nonempty (Doubled D (M.tensors r.stable) (b.coordinates r pairs)
      ((Catalog.category r smooth).continuous_neg (Catalog.components r smooth)) t hd)

namespace Data
variable {b r} (m : Data b r) (k : Parameter)
include m

omit hCharacterAction hPrimitive hNormalizedCenter hInducedSupport hClifford hRegularCharacters
  hFamilyOrder hGeometricCut hATranslation hAFiltration hAFamilies hACartans hVogan hLinearModels
  in
theorem rows : GoodFibre.Data (catalog b) r where
  smooth := smoothness m.smooth
  pairs := m.pairs
  nonzero := m.nonzero
  constants := m.constants
  tests := covered b
  doubled t h := by
    obtain ⟨u⟩ := m.doubled t h
    exact ⟨family u⟩

omit m in
abbrev scope (b : Catalog D M) (r : M.Registered) :=
  (GoodCharacter.catalog (catalog b)).scopeData r

omit hNormalizedCenter hInducedSupport hATranslation hAFiltration hAFamilies hACartans hVogan
  hLinearModels hRegularCharacters hFamilyOrder hGeometricCut in
theorem row (w : b.Wall r k) :
    Paper.Row (scope b r) (b.Special r k) (Construction.count k.xs k.s k.z) :=
  m.rows.row k w

def label : Labels k.xs k.s k.z → M.A := m.rows.rows.label k

omit hNormalizedCenter hInducedSupport hClifford hATranslation hAFiltration hAFamilies hACartans
  hVogan hLinearModels in
theorem member (t : Labels k.xs k.s k.z) :
    b.Special r k (M.rep k.s k.z (m.label k t)) ∧
    UnitaryLift.Unitarizable (M.rep k.s k.z (m.label k t)) ∧
    (b.charts r).ac k.xs k.s k.z (m.label k t) = GoodPacket.prediction k.orbit k.z t :=
  m.rows.rows.member k t

theorem classification (w : b.Wall r k) :
    Function.Bijective (fun t : Labels k.xs k.s k.z ↦
      Quotient.mk (Paper.iso (b.Special r k)) ⟨M.rep k.s k.z (m.label k t),(m.member k t).1⟩) ∧
    ∀ Y, b.Special r k Y → UnitaryLift.Unitarizable Y :=
  m.rows.classification k w

end Data

end BMSZ.Theory.GoodPrimitive
