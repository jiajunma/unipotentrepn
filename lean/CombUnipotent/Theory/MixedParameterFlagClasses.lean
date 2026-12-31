import CombUnipotent.Theory.MixedParameterSmooth

/-! # The map in Theorem 2.3 on the given section actions -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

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

include t m

theorem conclusions :
    Finite (Paper.Classes (intrinsic b k)) ∧
    Nat.card (Paper.Classes (intrinsic b k)) = Construction.count k.xs k.s k.z ∧
    ∀ X, intrinsic b k X → UnitaryLift.Unitarizable X :=
  (H.prepared o h).actual (originalCategory (realized v)) (originalModel (realized v)) t m o


set_option maxHeartbeats 1600000 in
theorem theorem_2_3 :
    ∃ e : Paper.Classes (F.frame.Special (TypeAPacket.plain _) L.rows) ×
        Paper.Classes (b.Special r (reducedParameter k p.fits)) ≃
          Paper.Classes (intrinsic b k),
      ∀ (x : c.problem.model.U) (y : residual b r k),
        ∃ (a : F.frame.Special (TypeAPacket.plain _) L.rows (c.family.rep x))
          (d : b.Special r (reducedParameter k p.fits)
            (M.rep k.s (reduced k.xs k.s k.z) y.val))
          (j : intrinsic b k (H.action (x,y))),
          e (Quotient.mk (Paper.iso _) ⟨_,a⟩,Quotient.mk (Paper.iso _) ⟨_,d⟩) =
              Quotient.mk (Paper.iso _) ⟨_,j⟩ ∧
            FromLevi k.s c.family x (M.rep k.s (reduced k.xs k.s k.z) y.val)
              (H.action (x,y)) ∧ UnitaryLift.Unitarizable (H.action (x,y)) := by
  obtain ⟨e,he⟩ := Levi.theorem_2_3 c (H.prepared o h)
    (originalCategory (realized v)) (originalModel (realized v)) t m o rfl
  refine ⟨e,fun x y ↦ ?_⟩
  obtain ⟨a,d,j,hj,_⟩ := he x y
  obtain ⟨u,hu⟩ := H.equality v.smooth (x,y) j
  exact ⟨a,d,u,hj.trans hu,H.normalized (x,y),(H.conclusions v o h t m).2.2 _ u⟩

end Bundle

end BMSZ.Theory.MixedParameter
