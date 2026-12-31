import CombUnipotent.Theory.SiegelPaperPoint

/-! # The fixed admissible form and the same differentiated action on all branches -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.Heisenberg
open Analysis (CompletedTensor Model pureTensor)
open scoped ContDiff
open _root_.ACResult _root_.ILS Orbit.MYD
open GoodDifferential

open GoodIntegral

namespace GoodSiegel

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
  [hVogan : Fact (LocalData.VoganOn D)] [hLinearModels : Fact (LocalData.LinearModelsOn D)]
  [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
  [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)]
  [hNormalizedTrace : Fact (LocalData.NormalizedTraceOn D)]

  [hSmoothVectors : Fact (LocalData.SmoothVectorsOn D)] {M : Models}
  {b : Catalog D M} {r : M.Registered} (m : Data b r)

namespace Row
variable {m} {xs : DualPart} {s : Kind} {z : Signs}
  {q : DualOrbit xs (root s)} (v : Row m q z)

variable (hz : Counting.Form xs s z)

omit hNormalizedCenter hInducedSupport hATranslation hAFiltration hAFamilies hACartans hVogan
  hLinearModels hCharacterIndependent hCharacterAdditive hNormalizedTrace in
theorem same_set : v.special = Special b q hz := by
  cases v with
  | good k _ => exact good_special b r k
  | mixed k _ _ _ _ _ | outside k _ _ _ => exact mixed_special b k

theorem on_form : Classifies (Special b q hz) v.integral := by
  rw [← v.same_set hz]
  exact v.classification

end Row

variable {m} {xs : DualPart} {s : Kind} {z : Signs}
  {q : DualOrbit xs (root s)} {Y : Action (M.G s z)}
  {hz : Counting.Form xs s z} (hY : Y ∈ (M.atlas s z).cw)
  (a : b.Categories)

def differential (q : DualOrbit xs (root s)) (hz : Counting.Form xs s z)
    (a : b.Categories) (hY : Y ∈ (M.atlas s z).cw) :
    (group b q hz).R →ₐ[ℂ] Module.End ℂ Y.V :=
  ((a s z (valid q hz)).derived Y hY).choose

omit hCharacterAction hPrimitive hNormalizedCenter hInducedSupport hClifford hRegularCharacters
  hFamilyOrder hGeometricCut hATranslation hAFiltration hAFamilies hACartans hVogan hLinearModels
  hCharacterIndependent hCharacterAdditive hNormalizedTrace hSmoothVectors in
theorem compatible (q : DualOrbit xs (root s)) (hz : Counting.Form xs s z) :
    InductionStep.Compatible (group b q hz).dirs (action b q hz Y) (differential q hz a hY) :=
  ((a s z (valid q hz)).derived Y hY).choose_spec

omit hCharacterAction hPrimitive hNormalizedCenter hInducedSupport hClifford hRegularCharacters
  hFamilyOrder hGeometricCut hATranslation hAFiltration hAFamilies hACartans hVogan hLinearModels
  hCharacterIndependent hCharacterAdditive hNormalizedTrace hSmoothVectors in
theorem unique {δ : (group b q hz).R →ₐ[ℂ] Module.End ℂ Y.V}
    (hδ : InductionStep.Compatible (group b q hz).dirs (action b q hz Y) δ) :
    δ = differential q hz a hY := by
  have := (a s z (valid q hz)).poly Y hY
  have : SeparatingDual ℂ Y.V := Moment.separating
  exact hδ.unique (compatible hY a q hz)

omit hCharacterAction hPrimitive hNormalizedCenter hInducedSupport hClifford hRegularCharacters
  hFamilyOrder hGeometricCut hATranslation hAFiltration hAFamilies hACartans hVogan hLinearModels
  hCharacterIndependent hCharacterAdditive hNormalizedTrace hSmoothVectors in
theorem special_iff (q : DualOrbit xs (root s)) (hz : Counting.Form xs s z) :
    Special b q hz Y ↔ Y.Simple ∧
      Genuine (group b q hz).base.native.defining (action b q hz Y) ∧
      ideal b q hz ≤ Annihilator.ideal (differential q hz a hY) := by
  constructor
  · rintro ⟨_,hs,hg,d,hd,h⟩
    rw [unique hY a hd] at h
    exact ⟨hs,hg,fun _ he ↦ Annihilator.mem.mpr (h _ he)⟩
  rintro ⟨hs,hg,h⟩
  exact ⟨hY,hs,hg,_,compatible hY a q hz,fun _ he ↦ Annihilator.mem.mp (h he)⟩

end GoodSiegel

end BMSZ.Theory
