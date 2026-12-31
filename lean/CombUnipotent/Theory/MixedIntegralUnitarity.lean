import CombUnipotent.Theory.MixedIntegralResult

/-! # Theorem 2.1 with both actual inducing integrals at any mixed parameter admitting a flag -/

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

namespace GoodSiegel.Data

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
  {b : Catalog D M} {r : M.Registered}
  (m : Data b r)

open MixedParameter MeasureTheory

variable {f : Key → Bool} {k : Key} {L : A.Linear}
  {F : TypeAPacket.Linear.Family L} {d : Segment.Data F}
  {p : Flag (enlarged b) k} (H : Direct (enlarged b) r f k d p)
  (x : Paints k) {Y : Action (M.G k.s k.z)}

variable (o : Second (enlarged b) r f k
    (MixedParameter.scope (enlarged b) r))
  (h : OnGroup (enlarged b) k)
  (t : (H.matrix.family m.realized o h).Registered)
  (u : Langlands.BlockData.Models (H.matrix.family m.realized o h).ambient)
include t u

set_option maxHeartbeats 1200000 in
/-- For every special representation the same unique pair gives the
classified normalized induction and the explicit invariant form. -/
theorem theorem_2_1_mixed (hy : intrinsic b k Y) :
    (∃! x : Paints k, m.InducedHaar H x Y) ∧ UnitaryLift.Unitarizable Y := by
  obtain ⟨x,hx,hu⟩ := H.realizes m.realized o h t u Y hy
  have hc := (m.induced_iff H x hy.2.1).mpr hx
  refine ⟨⟨x,hc,fun y h' ↦ hu y ((m.induced_iff H y hy.2.1).mp h')⟩,
    m.from_haar H x hc⟩

set_option maxHeartbeats 1200000 in
/-- Every pair occurs. The inverse at an arbitrary action is computed
by the same matrix sections as in the forward construction. -/
theorem integral_classes :
    ∃ e : Paints k ≃ Paper.Classes (intrinsic b k),
      ∀ x, ∃ j : intrinsic b k (H.target m.realized x),
        e x = Quotient.mk (Paper.iso _) ⟨_,j⟩ ∧
          m.InducedHaar H x (H.target m.realized x) := by
  obtain ⟨e,he⟩ := H.on_paints m.realized o h t u
  refine ⟨e,fun x ↦ ?_⟩
  obtain ⟨j,hj⟩ := (he x).1
  unfold MixedParameter.Direct.target
  rw [H.pair_eq]
  exact ⟨j,hj,(m.induced_iff H x j.2.1).mpr ⟨MixedParameter.Lift.same _⟩⟩

end GoodSiegel.Data

end BMSZ.Theory
