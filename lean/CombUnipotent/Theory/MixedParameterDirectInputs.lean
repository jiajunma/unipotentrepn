import CombUnipotent.Theory.MixedParameterDirectUnitary

/-! # The exact input bijection with the original good lift -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Direct
attribute [local instance] TypeAPacket.liftATranslation TypeAPacket.liftAFiltration
  TypeAPacket.liftAFamilies TypeAPacket.liftACartans
  TypeAPacket.liftVogan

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
  [hVogan : Fact (LocalData.VoganOn D)]
  [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
  [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)]
  [hNormalizedTrace : Fact (LocalData.NormalizedTraceOn D)] {M : Models} {b : Catalog D M}
  {r : M.Registered} {f : Key → Bool} {k : Key} {L : A.Linear}

  {F : TypeAPacket.Linear.Family L} {d : Segment.Data F} {p : Flag b k}
  (H : Direct b r f k d p)
  (v : b.Realized r) (o : Second b r f k (scope b r)) (h : OnGroup b k)
  (t : (H.matrix.family v o h).Registered)
  (m : Langlands.BlockData.Models (H.matrix.family v o h).ambient)
open Verified

def arguments : Paints k ≃ TypeAPacket.Linear.Paint L × residual b r k :=
  (Equiv.cast H.matrix.bundle.linear.source).symm.prodCongr
    ((H.matrix.bundle.prepared o h).smaller (originalCategory (realized v))
      (originalModel (realized v)) t m)

theorem arguments_apply (x : Paints k) :
    H.arguments v o h t m x = H.input v x := by
  apply Prod.ext
  · rfl
  · exact Subtype.ext ((H.matrix.bundle.residual_label v o h x).trans
      (H.matrix.bundle.source_label v x).symm)

include t m in
theorem bijective : Function.Bijective (H.input v) := by
  rw [← funext (H.arguments_apply v o h t m)]
  exact (H.arguments v o h t m).bijective

end Direct

end BMSZ.Theory.MixedParameter
