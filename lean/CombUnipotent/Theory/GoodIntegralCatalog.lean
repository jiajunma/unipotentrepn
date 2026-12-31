import CombUnipotent.Theory.GoodIntegralPlan

/-! # The original parabolic model supplies the lift plan and all charts -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg MeasureTheory
open Analysis.QuotientDual Analysis.Heisenberg.TensorIdentification
open Analysis.CompletedTensor Analysis.StarExact Analysis.RootDensity
open scoped Classical ComplexConjugate

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient Symplectic.Two.model_poly

open scoped InnerProductSpace
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower
open GoodCoinvariant GoodParameter GoodDifferential GoodParabolic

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
  {b : Catalog D M} {r : M.Registered} (k : Parameter)

omit hNormalizedCenter hInducedSupport hClifford hRegularCharacters hFamilyOrder hGeometricCut
  hATranslation hAFiltration hAFamilies hACartans hVogan hLinearModels in
theorem singleton (m : GoodSingleton.Data b r) :
    Gives (b.charts r) k.orbit k.z (m.label k) := by
  let G := m.rows.model m.spaces
  exact ⟨G.rows.plan,G.packet,fun _ ↦ rfl⟩

omit hNormalizedCenter hInducedSupport hClifford hRegularCharacters hFamilyOrder hGeometricCut
  hATranslation hAFiltration hAFamilies hACartans hVogan hLinearModels in
theorem character (m : GoodCharacter.Data b r) :
    Gives (b.charts r) k.orbit k.z (m.label k) :=
  singleton k m.rows

omit hNormalizedCenter hInducedSupport hClifford hRegularCharacters hFamilyOrder hGeometricCut
  hATranslation hAFiltration hAFamilies hACartans hVogan hLinearModels in
theorem primitive (m : GoodPrimitive.Data b r) :
    Gives (b.charts r) k.orbit k.z (m.label k) :=
  character k m.rows.rows

variable (m : GoodParabolic.Data b r)

def label : Labels k.xs k.s k.z → M.A := (m.groups.rows m.families).label k

omit hNormalizedCenter hInducedSupport hClifford hRegularCharacters hFamilyOrder hGeometricCut
  hATranslation hAFiltration hAFamilies hACartans hVogan hLinearModels in
include m in
theorem catalogue :
    Gives (b.charts r) k.orbit k.z (label k m) :=
  primitive k (m.groups.rows m.families)

omit hNormalizedCenter hInducedSupport hClifford hRegularCharacters hFamilyOrder hGeometricCut
  hATranslation hAFiltration hAFamilies hACartans hVogan hLinearModels in
theorem labelled (t : Labels k.xs k.s k.z) :
    Nonempty (Actual (b.position k r) k.orbit t (label k m t) (M.rep k.s k.z (label k m t))) :=
  @Gives.representative (M.tower r.stable) (b.charts r) k.s k.z (b.stage k) k.orbit
    (label k m) (catalogue k m) (b.position k r) t

theorem special (w : b.Wall r k) {Y : Action (M.G k.s k.z)} (hy : b.Special r k Y) :
    ∃! t : Labels k.xs k.s k.z, Nonempty (Actual (b.position k r) k.orbit t (label k m t) Y) :=
  @Gives.realizes (M.tower r.stable) (b.charts r) k.s k.z (b.stage k) k.orbit Y
    (label k m) (catalogue k m) (b.position k r) (b.Special r k)
    (fun t ↦ ((m.groups.rows m.families).member k t).1) (m.classification k w).1 hy

end BMSZ.Theory.GoodIntegral
