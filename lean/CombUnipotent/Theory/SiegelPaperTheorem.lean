import CombUnipotent.Theory.SiegelPaperAction

/-! # Theorem 2.1 and the Pieri count with the stable ideal of (2.2) -/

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

theorem packet :
    Finite (Paper.Classes (Special b q hz)) ∧
    Construction.count? xs s z = some (Nat.card (Paper.Classes (Special b q hz))) ∧
    Classifies (Special b q hz) (fun x ↦ v.integral (fromPieri q z x)) := by
  rw [← v.same_set hz]
  exact ⟨v.count.1,v.count.2,v.pieri⟩

variable {Y : Action (M.G s z)} (hy : Y ∈ (M.atlas s z).cw)
  (hs : Y.Simple) (hg : Genuine (group b q hz).base.native.defining (action b q hz Y))

include hs hg in
theorem from_ideal
    (h : ideal b q hz ≤ Annihilator.ideal (differential q hz m.groups.smooth hy)) :
    (∃! i : Induced q z, v.integral i Y) ∧ UnitaryLift.Unitarizable Y :=
  (v.on_form hz).realizes ((special_iff hy m.groups.smooth q hz).mpr ⟨hs,hg,h⟩)

include hs hg in
/-- The maximality condition is for the invariant center, even if the
ordinary center is larger. This statement applies to any permitted
complex adjoint action and has no orientation input in its ideal. -/
theorem theorem_2_1_at_ideal {H : Type} [_root_.Group H]
    (A : (group b q hz).F.Action H) {I : TwoSidedIdeal (group b q hz).R}
    (unique : Maximal (A.Admissible (evaluation b q hz)) I)
    (h : I ≤ Annihilator.ideal (differential q hz m.groups.smooth hy)) :
    (∃! i : Pieri.Indices q z .I × Fin (twists (Counting.good xs s) s),
      v.integral (fromPieri q z i) Y) ∧ UnitaryLift.Unitarizable Y := by
  rw [(maximal b q hz A I).mp unique] at h
  exact (v.packet hz).2.2.realizes
    ((special_iff hy m.groups.smooth q hz).mpr ⟨hs,hg,h⟩)

end Row
end GoodSiegel

end BMSZ.Theory
