import CombUnipotent.Theory.MixedParameterMatrixTrace

/-! # Determinant equivariance before the ambient classification -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace MatrixBundle
open Verified
variable {D : LocalData} [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)]
  [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)] {M : Models} {b : Catalog D M}
  {r : M.Registered} {f : Key → Bool} {k : Key} {L : A.Linear}

  {F : TypeAPacket.Linear.Family L} {c : TypeAPacket.Linear.Segments F} {p : Flag b k}
  (H : MatrixBundle b r f k c p)
  (v : b.Realized r) (o : Second b r f k (scope b r)) (h : OnGroup b k)
  (hs : k.s ≠ .M) (m : H.Full hs)

include m in
/-- The induced permutation is already determined on ordinary
representatives. This uses no ambient counting comparison. -/
theorem permutes (x : c.problem.model.U) (y y' : (charts b r f).Residual k.xs k.s k.z)
    (e : y'.val = (p.smaller_closed r f v.smooth).label y.val) :
    (H.family v o h).ind (x,y') =
      (Flag.target_closed r f k v.smooth).label ((H.family v o h).ind (x,y)) := by
  have a : CharacterIso (M.rep k.s (reduced k.xs k.s k.z) y.val)
      (M.rep k.s (reduced k.xs k.s k.z) y'.val) (Flag.det (p.smaller r f)) := by
    rw [e]
    exact (p.smaller_closed r f v.smooth).model _ (in_atlas y)
  have b' := (H.pair v o h hs m x y y').intertwiner a
  let j := Flag.target_closed r f k v.smooth
  let i := (H.family v o h).ind (x,y)
  have hi : i ∈ M.valid k.s k.z := (H.family v o h).cw _
  have hj : Action.Match (GoodTower.twist (Flag.det (position b r f k)) (M.rep k.s k.z i))
      (M.rep k.s k.z (j.label i)) :=
    matchOfEquiv (j.model i hi).e (j.model i hi).comm
  exact (M.atlas k.s k.z).separate _ ((H.family v o h).cw _) _ ((j.label_valid i).mp hi)
    ⟨TypeAPacket.compose (TypeAPacket.inverse b'.some) hj⟩

end MatrixBundle

end BMSZ.Theory.MixedParameter
