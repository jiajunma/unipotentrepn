import CombUnipotent.Theory.MixedParameterOrientation

/-! # Agreement with actual isomorphism classes before the parabolic comparison -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

open Analysis.SectionTen

variable {D : LocalData} [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)] {M : Models} (b : Catalog D M)
  (r : M.Registered) (f : Key → Bool) (k : Key)

omit hRegularCharacters hFamilyOrder hGeometricCut in
theorem contained : (stable b r f k : Set (stage b k (f k)).R) ⊆ (stage b k (f k)).ideal := by
  by_cases he : Exceptional k.xs k.s
  · rw [oriented b k (f k) (E := scope b r) he]
    exact fun _ hx ↦ hx.1
  rw [ordinary b k (f k) (E := scope b r) he]

variable (a : SmoothCategory (M.representatives r.stable) (b.charts r))
  (o : Second b r f k (scope b r))

/-- The only counting input to this equivalence is the opposite
orientation when it occurs. It does not require a parabolic. -/
theorem killed (x : M.A) (u₀ : SmoothCategory (M.representatives r.stable) (b.charts r))
    (v₀ : Second b r f k (scope b r)) :
    (position b r f k).Killed (stable b r f k) x ↔ (charts b r f).Belongs k.xs k.s k.z x := by
  constructor
  · rintro ⟨hi,hg,q,hq⟩
    have eq := determines k.orbit (chart b r f k (E := scope b r) v₀)
      (adjoint b k (f k) (E := scope b r)) q hi hg hq
    exact q.belongs_iff.mpr ⟨hi,hg,eq⟩
  intro h
  obtain ⟨q⟩ := (category b r f u₀).differentiated (position b r f k) x h.irr.1
  obtain ⟨hi,hg,hq⟩ := q.identified h
  exact ⟨hi,hg,q,by rw [hq]; exact contained b r f k⟩

def indices : ((position b r f k).packet (stable b r f k)).U ≃
    (charts b r f).Unip k.xs k.s k.z :=
  Equiv.subtypeEquivRight (fun x ↦ killed b r f k x a o)

omit hRegularCharacters hFamilyOrder hGeometricCut in
include a in
theorem representatives : Paper.Representatives (intrinsic b k)
    ((position b r f k).packet (stable b r f k)).rep := by
  rw [← special_eq b k r f]
  exact Paper.other (GoodTower.paper (M.representatives r.stable) k.s k.z)
    ((category b r f a).differentiated (position b r f k)) _

def equivalence : (charts b r f).Unip k.xs k.s k.z ≃ Paper.Classes (intrinsic b k) :=
  (indices b r f k a o).symm.trans (representatives b r f k a).equivalence

theorem compare (x : (charts b r f).Unip k.xs k.s k.z) :
    ∃ h : intrinsic b k (M.rep k.s k.z x.val),
      equivalence b r f k a o x = Quotient.mk (Paper.iso _) ⟨M.rep k.s k.z x.val,h⟩ :=
  ⟨(representatives b r f k a).member ((indices b r f k a o).symm x),rfl⟩

end BMSZ.Theory.MixedParameter
