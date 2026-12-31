import CombUnipotent.Theory.MixedParameterDetClosed

/-! # Supplying the normalized determinant comparison in the trace calculation -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

theorem in_atlas {T : Tower} {C : Charts T} {xs : DualPart} {s : Kind} {z : Signs}
    (a : C.Unip xs s z) : a.val ∈ T.cw s z := by
  obtain ⟨S,_,_,hs,hz,⟨_,h,_⟩,_⟩ := a.property
  rw [hs,hz] at h
  exact h

namespace MatrixBundle
open Verified
variable {D : LocalData} [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)] [hClifford : Fact (LocalData.CliffordOn D)]
  [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)] {M : Models} {b : Catalog D M}
  {r : M.Registered} {f : Key → Bool} {k : Key} {L : A.Linear}

  {F : TypeAPacket.Linear.Family L} {c : TypeAPacket.Linear.Segments F} {p : Flag b k}
  (H : MatrixBundle b r f k c p)
  (v : b.Realized r) (o : Second b r f k (scope b r)) (h : OnGroup b k)
  (hs : k.s ≠ .M) (m : H.Full hs)

open Langlands

variable (A : Sheet (scope (catalog b) r) ((charts (catalog b) r f).Unip k.xs k.s k.z))
  (B : Sheet (scope (catalog b) r) ((charts (catalog b) r f).Residual k.xs k.s k.z))
  (t : FullTrace (M.tower r.stable) k.s k.z)
  (ht : t.X ∈ D.characters (M.G k.s k.z)) (cw : t.X.cw = (M.atlas k.s k.z).cw)
  (i : ∀ x, (A.system.det x).val = (Flag.target_closed r f k v.smooth).label x.val)
  (j : ∀ y, (B.system.det y).val = (p.smaller_closed r f v.smooth).label y.val)

/-- The two sheet identifications only need to respect the determinant
permutations on labels. All induced intertwiners come from the matrix models. -/
def trace : DetSections (H.family v o h).ambient A B where
  t := t
  hx := ht
  atlas := by
    rw [cw]
    exact GoodTower.paper (M.representatives r.stable) k.s k.z
  δ := Flag.det (position b r f k)
  χ := Flag.det (p.smaller r f)
  closed := by
    rw [cw]
    exact Flag.target_closed r f k v.smooth
  target x := by
    rw [i]
    exact (Flag.target_closed r f k v.smooth).model _ (in_atlas x)
  residual y := by
    rw [j]
    exact (p.smaller_closed r f v.smooth).model _ (in_atlas y)
  pair x y := H.pair v o h hs m x y (B.system.det y)

end MatrixBundle

end BMSZ.Theory.MixedParameter
