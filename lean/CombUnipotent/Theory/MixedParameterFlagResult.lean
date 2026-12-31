import CombUnipotent.Theory.MixedParameterFlagTransport

/-! # The normalized induction of a linear segment and the original good lift -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

open InducedUnitary

/-- Formula (2.6) on the actual inducing action. -/
def induces (s : Kind) {q : Bool} {xs : DualPart} {G H : Type} [_root_.Group G] [_root_.Group H]
    (X : Action (GLUnitary.Group q xs)) (Y : Action H) (Z : Action G) : Prop :=
  if s = .M then ∃ hr : q = false, Normalized (GLUnitary.covered hr X) Y Z
  else Normalized X Y Z

namespace Bundle
open Verified
attribute [local instance] TypeAPacket.liftATranslation TypeAPacket.liftAFiltration
  TypeAPacket.liftAFamilies TypeAPacket.liftACartans
  TypeAPacket.liftVogan TypeAPacket.liftLinearModels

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
  [hNormalizedTrace : Fact (LocalData.NormalizedTraceOn D)] {M : Models} {b : Catalog D M}
  {r : M.Registered} {f : Key → Bool} {k : Key} {L : A.Linear}

  {F : TypeAPacket.Linear.Family L} {c : TypeAPacket.Linear.Segments F} {p : Flag b k}
  (H : Bundle b r f k c p)
  (v : b.Realized r) (o : Second b r f k (scope b r)) (h : OnGroup b k)
  (t : (H.family v o h).Registered)
  (m : Langlands.BlockData.Models (H.family v o h).ambient)

omit hNormalizedCenter hInducedSupport hClifford hRegularCharacters hFamilyOrder hGeometricCut
  hATranslation hAFiltration hAFamilies hACartans hVogan hLinearModels hCharacterIndependent
  hCharacterAdditive hNormalizedTrace in
theorem from_segment (x : Paints k) :
    induces k.s (c.induced (H.paint x))
      (M.rep k.s (reduced k.xs k.s k.z) (v.label (reducedParameter k p.fits) x.2))
      (H.action (H.source v x)) := by
  have e := H.segment_match v x
  have a := H.normalized (H.source v x)
  rw [H.source_label] at a
  unfold FromLevi at a
  unfold induces
  split
  · rename_i hs
    rw [ite_eq_left hs] at a
    obtain ⟨hr,hp⟩ := a
    exact ⟨hr,Flag.changeLinear hp (Flag.twisted hr e)⟩
  · rename_i hs
    rw [ite_eq_right hs] at a
    exact Flag.changeLinear a e

include t m in
theorem on_paints :
    ∃ e : Paints k ≃ Paper.Classes (intrinsic b k),
      ∀ x, let Y := H.action (H.source v x)
        (∃ j : intrinsic b k Y, e x = Quotient.mk (Paper.iso _) ⟨Y,j⟩) ∧
        induces k.s (c.induced (H.paint x))
          (M.rep k.s (reduced k.xs k.s k.z) (v.label (reducedParameter k p.fits) x.2)) Y ∧
        UnitaryLift.Unitarizable Y := by
  obtain ⟨e,he⟩ := (H.prepared o h).realized (realized v) t m o
  refine ⟨e,fun x ↦ ?_⟩
  obtain ⟨⟨a,ha⟩,_⟩ := he x
  obtain ⟨j,hj⟩ := H.equality v.smooth ((H.prepared o h).pair (realized v) x) a
  refine ⟨?_,H.from_segment v x,?_⟩
  · rw [← H.same_source v o h]
    exact ⟨j,ha.trans hj⟩
  · rw [← H.same_source v o h]
    exact (H.conclusions v o h t m).2.2 _ j

end Bundle

end BMSZ.Theory.MixedParameter
