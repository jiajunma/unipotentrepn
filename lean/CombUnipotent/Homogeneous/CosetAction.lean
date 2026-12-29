import CombUnipotent.Homogeneous.QuotientRegular

/-! # Regularity of orbit maps and the group action on cosets -/

noncomputable section
namespace BMSZ.Homogeneous
open scoped Classical

variable {K G H : Type*} [Field K] [Group G] [Group H] {U : Subgroup G}
  {B : CoordAlg K G} {C : CoordAlg K (G ⧸ U)} {D : CoordAlg K H}

theorem coset_smul (U : Subgroup G) (a b : G) :
    a • (b : G ⧸ U) = ((a*b : G) : G ⧸ U) := rfl

theorem orbit_projection (q : QuotientCoords U C B) :
    RegularPull B C (QuotientGroup.mk : G → G ⧸ U) :=
  fun _ h ↦ q.sub (lift_pull C _ h)

theorem translate_orbit (q : QuotientCoords U C B) (y : G ⧸ U) :
    RegularPull B C (fun g : G ↦ g • y) := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective y
  exact (orbit_projection q).comp (q.group.right x)

theorem quotient_action [CharZero K] [IsAlgClosed K] (q : QuotientCoords U C B) (f : C)
    (g : G) (y : G ⧸ U) : RegAt (productRing B C) (fun p : G × (G ⧸ U) ↦ f.val (p.1 • p.2)) (g,y) := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective y
  apply (joint_regular q q.group _ g x).mpr
  exact RegAt.polynomial ((orbit_projection q).comp q.group.mul f.property) _

end BMSZ.Homogeneous
