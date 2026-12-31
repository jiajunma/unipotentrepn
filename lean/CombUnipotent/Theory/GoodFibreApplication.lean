import CombUnipotent.Theory.GoodFibreOrigin

/-! # The good-parity theorem without an initial cycle input -/

noncomputable section

namespace BMSZ.Theory.GoodFibre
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
open GoodOrigin
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal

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

/-- Two choices remain at the local rows. At small stages choose
orbit tests only. Above them choose the specified doubled families. -/
structure Data : Prop where
  smooth : b.Categories
  pairs : Catalog.Pairs M
  nonzero : GoodSingleton.Nonzero M
  constants : b.Constants
  tests : ∀ {xs : DualPart} (t : Paint xs), (b.stages.obj t).sig.dim ≤ 1 →
    (D.orbitFrames (b.stages.obj t)).Nonempty
  doubled : ∀ {xs : DualPart} {x : ℕ} (t : Paint (x :: xs)) (hd : 2 ≤ (b.stages.obj t).sig.dim),
    Nonempty (Doubled D (M.tensors r.stable) (b.coordinates r pairs)
      ((Catalog.category r smooth).continuous_neg (Catalog.components r smooth)) t hd)

namespace Data
variable {b r} (m : Data b r) (k : Parameter)
include m

omit hCharacterAction hPrimitive hNormalizedCenter hInducedSupport hClifford hRegularCharacters
  hFamilyOrder hGeometricCut hATranslation hAFiltration hAFamilies hACartans hVogan hLinearModels
  in
theorem rows : GoodCharacter.Data b r where
  smooth := m.smooth
  pairs := m.pairs
  nonzero := m.nonzero
  constants := m.constants
  origin t h := by
    obtain ⟨u,hu⟩ := m.tests t h
    exact origin b t h u hu
  doubled := m.doubled

omit hNormalizedCenter hInducedSupport hATranslation hAFiltration hAFamilies hACartans hVogan
  hLinearModels hRegularCharacters hFamilyOrder hGeometricCut in
theorem row (w : b.Wall r k) :
    Paper.Row ((GoodCharacter.catalog b).scopeData r) (b.Special r k)
      (Construction.count k.xs k.s k.z) :=
  m.rows.row k w

theorem classification (w : b.Wall r k) :
    Function.Bijective (fun t : Labels k.xs k.s k.z ↦
      Quotient.mk (Paper.iso (b.Special r k))
        ⟨M.rep k.s k.z (m.rows.label k t),(m.rows.member k t).1⟩) ∧
    ∀ Y, b.Special r k Y → UnitaryLift.Unitarizable Y :=
  ⟨m.rows.bijective k w,(m.row k w).count_and_form.2.2⟩

end Data

end BMSZ.Theory.GoodFibre
