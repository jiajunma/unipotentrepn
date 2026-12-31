import CombUnipotent.Theory.MixedParameterDirectInputs

/-! # Uniqueness of the actual inducing inputs and recovery from an arbitrary representative -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Direct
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

  {F : TypeAPacket.Linear.Family L} {d : Segment.Data F} {p : Flag b k}
  (H : Direct b r f k d p)
  (v : b.Realized r) (o : Second b r f k (scope b r)) (h : OnGroup b k)
  (t : (H.matrix.family v o h).Registered)
  (m : Langlands.BlockData.Models (H.matrix.family v o h).ambient)

include t m

theorem classes :
    ∃ e : TypeAPacket.Linear.Paint L × residual b r k ≃ Paper.Classes (intrinsic b k),
      ∀ x, ∃ i : intrinsic b k (H.action x),
        e x = Quotient.mk (Paper.iso _) ⟨H.action x,i⟩ := by
  obtain ⟨e,he⟩ := H.on_lifts v o h t m
  refine ⟨(H.arguments v o h t m).symm.trans e,fun x ↦ ?_⟩
  obtain ⟨y,rfl⟩ := (H.arguments v o h t m).surjective x
  rw [Equiv.trans_apply,Equiv.symm_apply_apply,H.arguments_apply]
  exact (he y).1

theorem separate {x y : TypeAPacket.Linear.Paint L × residual b r k}
    (a : Action.Match (H.action x) (H.action y)) : x = y := by
  obtain ⟨e,he⟩ := H.classes v o h t m
  apply e.injective
  obtain ⟨i,hi⟩ := he x
  obtain ⟨j,hj⟩ := he y
  exact hi.trans ((Quotient.sound (s := Paper.iso _) ⟨a⟩).trans hj.symm)

theorem realizes (Y : Action (M.G k.s k.z)) (i : intrinsic b k Y) :
    ∃! x : Paints k, Nonempty (Action.Match (H.action (H.input v x)) Y) := by
  obtain ⟨e,he⟩ := H.on_lifts v o h t m
  obtain ⟨x,hx⟩ := e.surjective (Quotient.mk (Paper.iso _) ⟨_,i⟩)
  obtain ⟨j,hj⟩ := (he x).1
  have a : Nonempty (Action.Match (H.action (H.input v x)) Y) :=
    Quotient.exact (hj.symm.trans hx)
  refine ⟨x,a,fun y hy ↦ ?_⟩
  exact (H.bijective v o h t m).1 (H.separate v o h t m
    (TypeAPacket.compose hy.some (TypeAPacket.inverse a.some)))

end Direct

end BMSZ.Theory.MixedParameter
