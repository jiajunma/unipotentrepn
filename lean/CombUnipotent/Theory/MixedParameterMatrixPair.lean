import CombUnipotent.Theory.MixedParameterMatrixLabels

/-! # The determinant pair on the ambient induced family -/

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

abbrev family := H.bundle.family v o h

def pair (x : c.problem.model.U) (y y' : (charts b r f).Residual k.xs k.s k.z) :
    SmoothInduction.Pair ((H.family v o h).linear.rep x)
      (M.rep k.s (reduced k.xs k.s k.z) y.val)
      (M.rep k.s (reduced k.xs k.s k.z) y'.val)
      (M.rep k.s k.z ((H.family v o h).ind (x,y))) (M.rep k.s k.z ((H.family v o h).ind (x,y')))
      (Flag.det (position b r f k)) (Flag.det (p.smaller r f)) :=
  (H.labelled hs (x,y)).pair (H.labelled hs (x,y'))
    (H.labelled_full hs m v.smooth (x,y)) (H.labelled_full hs m v.smooth (x,y'))

end MatrixBundle

end BMSZ.Theory.MixedParameter
