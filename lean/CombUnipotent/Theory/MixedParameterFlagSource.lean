import CombUnipotent.Theory.MixedParameterFlagClasses

/-! # Both entries of the source are computed before the ambient comparison -/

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
  [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)]
  [hATranslation : Fact (LocalData.ATranslationOn D)]
  [hAFiltration : Fact (LocalData.AFiltrationOn D)]
  [hAFamilies : Fact (LocalData.AFamiliesOn D)] [hACartans : Fact (LocalData.ACartansOn D)]
  [hVogan : Fact (LocalData.VoganOn D)] {M : Models} {b : Catalog D M}
  {r : M.Registered} {f : Key → Bool} {k : Key} {L : A.Linear}
  {F : TypeAPacket.Linear.Family L} {c : TypeAPacket.Linear.Segments F} {p : Flag b k}
  (H : Bundle b r f k c p)
  (v : b.Realized r)

def paint (x : Paints k) : TypeAPacket.Linear.Paint L :=
  (Equiv.cast H.linear.source).symm x.1

omit hCharacterAction hPrimitive hRegularCharacters hFamilyOrder hGeometricCut in
theorem segment (x : Paints k) :
    H.linear.gl.symm x.1 = c.label (H.paint x) := by
  apply H.linear.gl.injective
  rw [Equiv.apply_symm_apply]
  exact ((Equiv.cast H.linear.source).apply_symm_apply x.1).symm.trans
    (H.linear.gl_apply (H.paint x)).symm

def source (x : Paints k) : c.problem.model.U × residual b r k :=
  (c.label (H.paint x),(originalModel v).lift k.orbit.good (reduced k.xs k.s k.z) x.2)

omit hRegularCharacters hFamilyOrder hGeometricCut hATranslation hAFiltration hAFamilies hACartans
  hVogan in
theorem source_label (x : Paints k) :
    (H.source v x).2.val = v.label (reducedParameter k p.fits) x.2 :=
  same_lift v (reducedParameter k p.fits) x.2

def segment_match (x : Paints k) :
    Action.Match (c.family.rep (H.source v x).1) (c.induced (H.paint x)) :=
  c.comparison (H.paint x)

variable (o : Second b r f k (scope b r)) (h : OnGroup b k)

theorem same_source (x : Paints k) : (H.prepared o h).pair (realized v) x = H.source v x := by
  apply Prod.ext
  · exact H.segment x
  · exact Subtype.ext ((H.residual_label v o h x).trans (H.source_label v x).symm)

end Bundle

end BMSZ.Theory.MixedParameter
