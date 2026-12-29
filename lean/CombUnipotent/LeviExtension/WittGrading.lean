import CombUnipotent.Orbit.LeviDiagonal

/-! # The split grading on the real isotropic decomposition -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)

/-- The differential of the scalar on the linear Levi block. -/
def grading : End ℂ V := hE.diagonal 1 0

theorem grading_blocks (x : Blocks Q E) :
    grading hE (hE.coordinates x) = hE.coordinates (x.1,0,-x.2.2) := by
  have h (w : opposite Q E) : hE.partnerEnd 1 w = -w := by
    apply hE.dualPartner.injective
    rw [map_neg]
    ext u
    exact hE.partner_end 1 u w
  rw [grading,diagonal_apply,h]
  rfl

theorem grading_left {x : V} (hx : x ∈ E) : grading hE x = x :=
  hE.diagonal_left 1 0 ⟨x,hx⟩

theorem grading_middle {x : V} (hx : x ∈ middle Q E) : grading hE x = 0 :=
  hE.diagonal_middle 1 0 ⟨x,hx⟩

theorem grading_right {x : V} (hx : x ∈ opposite Q E) : grading hE x = -x := by
  simpa [coordinates_apply] using grading_blocks hE (0,0,⟨x,hx⟩)

theorem grading_positive (x : V) : grading hE x = x ↔ x ∈ E := by
  refine ⟨?_,grading_left hE⟩
  obtain ⟨⟨u,v,w⟩,rfl⟩ := hE.coordinates.surjective x
  rw [grading_blocks,hE.coordinates.injective.eq_iff]
  intro e
  have ev : (0 : middle Q E) = v := congrArg (fun x ↦ x.2.1) e
  have ew : -w = w := congrArg (fun x ↦ x.2.2) e
  have hw : w = 0 := by
    have ht : (2 : ℂ) • w = 0 := by
      rw [two_smul]
      simpa only [ew] using neg_add_cancel w
    exact (smul_eq_zero.mp ht).resolve_left two_ne_zero
  simpa only [coordinates_apply,← ev,hw,Submodule.coe_zero,add_zero] using u.prop

end BMSZ.Theory.LeviExtension.CompactBase
