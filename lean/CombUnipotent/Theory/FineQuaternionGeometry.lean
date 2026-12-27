import CombUnipotent.Theory.FineQuaternionLinear

/-! # The compact square from the parabolic embedding and its Levi projection -/

noncomputable section

namespace BMSZ.Theory.FineQuaternion
open BMSZ.Orbit
open FineSections (toParabolic)
open GoodUnitary (Slots)
open CharacterSpace
open scoped Classical

variable {G M N : Type} [Group G] [Group M] [Group N]
    [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace N]
    {p : Parabolic M G} {W : Subgroup N}

/-- Use the ordinary constant term embedding and the same ambient
compact subgroup. The projection lands in the GL coordinates of the
inner normalized model. -/
structure Geometry (p : Parabolic M G) (W : Subgroup N) where
  Q : Subgroup G
  closed : IsClosed (Q : Set G)
  coord : M ≃* N
  levi : Q →* N
  continuous : Continuous levi
  inside : ∀ m, p.embed m ∈ Q
  retract : ∀ m, levi ⟨p.embed m,inside m⟩ = coord m
  compact : ∀ q : Q, q.val ∈ p.K → levi q ∈ W
  embed : ∀ w : W, p.embed (coord.symm w) ∈ p.K

namespace Geometry
variable (d : Geometry p W)

def projection : d.Q.comap p.K.subtype →* W :=
  (d.levi.comp (toParabolic _ _)).codRestrict W fun h ↦
    d.compact (toParabolic _ _ h) h.val.property

omit [IsTopologicalGroup G] in
theorem projection_continuous : Continuous d.projection :=
  (d.continuous.comp
    ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _)).subtype_mk _

omit [IsTopologicalGroup G] in
theorem onto : Function.Surjective d.projection := by
  intro w
  let m := d.coord.symm w
  let k : p.K := ⟨p.embed m,d.embed w⟩
  let h : d.Q.comap p.K.subtype := ⟨k,d.inside m⟩
  exact ⟨h,Subtype.ext ((d.retract m).trans (d.coord.apply_symm_apply _))⟩

omit [IsTopologicalGroup G] in
theorem compact_intersection [CompactSpace p.K] : CompactSpace ↥(d.Q.comap p.K.subtype) :=
  isCompact_iff_compactSpace.mp ((d.closed.preimage continuous_subtypeVal).isCompact)

/-- The compact stabilizer of the combined flag is the inverse image
of the compact stabilizer of the inner flag. -/
def refine (L : Subgroup W) : L.comap d.projection →* L :=
  (d.projection.comp (L.comap d.projection).subtype).codRestrict L fun h ↦ h.property

omit [IsTopologicalGroup G] in
theorem square (L : Subgroup W) :
    FineStage.Square d.projection L.subtype (L.comap d.projection).subtype (d.refine L) where
  onto := d.onto
  commute _ := rfl
  lift h u hu := ⟨⟨h,(show d.projection h ∈ L by rw [hu]; exact u.property)⟩,rfl,Subtype.ext hu⟩

end Geometry

end BMSZ.Theory.FineQuaternion
