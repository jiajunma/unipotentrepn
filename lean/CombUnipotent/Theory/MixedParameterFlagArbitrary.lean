import CombUnipotent.Theory.MixedParameterFlagRight

/-! # The induction formula on arbitrary representatives of both input classes -/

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

include t m in
/-- Every pair of actions satisfying (2.2) may be used in the
normalized model for the image of its two classes. -/
theorem on_actions :
    ∃ e : Paper.Classes (F.frame.Special (TypeAPacket.plain _) L.rows) ×
        Paper.Classes (b.Special r (reducedParameter k p.fits)) ≃
          Paper.Classes (intrinsic b k),
      ∀ (X : Action (TypeAPacket.Linear.Group L))
        (Y : Action (M.G k.s (reduced k.xs k.s k.z)))
        (a : F.frame.Special (TypeAPacket.plain _) L.rows X)
        (d : b.Special r (reducedParameter k p.fits) Y),
        ∃ (x : c.problem.model.U × residual b r k) (j : intrinsic b k (H.action x)),
          e (Quotient.mk (Paper.iso _) ⟨_,a⟩,Quotient.mk (Paper.iso _) ⟨_,d⟩) =
              Quotient.mk (Paper.iso _) ⟨_,j⟩ ∧
            induces k.s X Y (H.action x) ∧ UnitaryLift.Unitarizable (H.action x) := by
  obtain ⟨e,he⟩ := H.theorem_2_3 v o h t m
  refine ⟨e,fun X Y a d ↦ ?_⟩
  obtain ⟨x,hx⟩ := (Levi.classes c).surjective (Quotient.mk (Paper.iso _) ⟨_,a⟩)
  let i := reducedParameter k p.fits
  obtain ⟨y,hy⟩ := (b.equivalence r i (originalCategory v)).surjective
    (Quotient.mk (Paper.iso _) ⟨_,d⟩)
  obtain ⟨a',d',j,eq,u,unit⟩ := he x y
  obtain ⟨_,hu⟩ := Levi.classes_apply c x
  obtain ⟨_,hv⟩ := b.compare r i (originalCategory v) y
  have ex : Quotient.mk (Paper.iso _) ⟨_,a'⟩ = Quotient.mk (Paper.iso _) ⟨_,a⟩ :=
    hu.symm.trans hx
  have ey : Quotient.mk (Paper.iso _) ⟨_,d'⟩ = Quotient.mk (Paper.iso _) ⟨_,d⟩ :=
    hv.symm.trans hy
  have mx : Nonempty (Action.Match (c.family.rep x) X) := Quotient.exact ex
  have my : Nonempty (Action.Match (M.rep k.s (reduced k.xs k.s k.z) y.val) Y) :=
    Quotient.exact ey
  refine ⟨(x,y),j,?_,induces.matching u mx.some my.some,unit⟩
  exact (congrArg e (congrArg₂ Prod.mk ex.symm ey.symm)).trans eq

end Bundle

end BMSZ.Theory.MixedParameter
