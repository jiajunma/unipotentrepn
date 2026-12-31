import CombUnipotent.Theory.GoodIntegralOpenPacket

/-! # The original action at a maximal admissible ideal on the fixed flags -/

noncomputable section

namespace BMSZ.Theory
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module

open GoodIntegral GoodCoinvariant GoodParameter GoodOscillator GoodDifferential
open DualPart Orbit Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower
variable (D : LocalData) {M : Models}
attribute [local instance] GoodCharacter.expanded_character GoodPrimitive.expanded_primitive
variable [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)]
  [hNormalizedCenter : Fact (LocalData.NormalizedCenterOn D)]
  [hInducedSupport : Fact (LocalData.InducedSupportOn D)]
  [hClifford : Fact (LocalData.CliffordOn D)]
  [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)]
  [hATranslation : Fact (LocalData.ATranslationOn D)]
  [hAFiltration : Fact (LocalData.AFiltrationOn D)]
  [hAFamilies : Fact (LocalData.AFamiliesOn D)]
  [hACartans : Fact (LocalData.ACartansOn D)]
  [hVogan : Fact (LocalData.VoganOn D)]
  [hLinearModels : Fact (LocalData.LinearModelsOn D)]
  [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn D)]
  [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn D)]
  [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
  [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)]
  [hNormalizedTrace : Fact (LocalData.NormalizedTraceOn D)]
  [hSmoothVectors : Fact (LocalData.SmoothVectorsOn D)]
variable (b : Catalog D M)
  (r : M.Registered) (t : LieModels b)
open Directional WavefrontRow
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open _root_.ACResult Orbit.MYD

variable {xs : DualPart} {s : Kind} {z : Signs}
  (q : DualOrbit xs (root s)) (hz : Counting.Form xs s z)

open GoodSiegel

namespace GoodIntegral.OpenData
variable {D b r t q} (v : OpenData b r t)
  (w : GoodSiegel.Row v.siegel q z)

omit hCharacterAction hPrimitive hNormalizedCenter hInducedSupport hClifford hRegularCharacters
  hFamilyOrder hGeometricCut hATranslation hAFiltration hAFamilies hACartans hVogan hLinearModels
  hSchmidVilonen hWavefrontInduction hCharacterIndependent hCharacterAdditive hNormalizedTrace
  hSmoothVectors in
theorem original_categories (v : OpenData b r t) : b.Categories := by
  intro s z h
  obtain ⟨p,c,e,f,d,l,u⟩ := v.groups.smooth s z h
  exact ⟨p,c,e,f,d,l,u⟩

theorem original_action
    {Y : Action (M.G s z)} (hy : Y ∈ (M.atlas s z).cw) (hs : Y.Simple)
    (hg : Genuine (group b q hz).base.native.defining (GoodSiegel.action b q hz Y))
    {H : Type} [_root_.Group H] (A : (group b q hz).F.Action H)
    {I : TwoSidedIdeal (group b q hz).R} (hm : Maximal (A.Admissible (evaluation b q hz)) I)
    (hi : I ≤ Annihilator.ideal (differential q hz (original_categories v) hy)) :
    (∃! i : Pieri.Indices q z .I × Fin (twists (Counting.good xs s) s),
      w.integral (fromPieri q z i) Y) ∧ UnitaryLift.Unitarizable Y :=
  w.theorem_2_1_at_ideal hz hy hs hg A hm hi

end GoodIntegral.OpenData

end BMSZ.Theory
