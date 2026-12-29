import CombUnipotent.Orbit.Eigenflag.FrameMotion

/-! # All incidence velocities in the fixed frame -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {D A : Module.End ℂ V}

variable {H F : Module.End ℂ V} {a : ℂ}

/-- In the fixed flag frame the free directions are conjugation
by the stabilizer and the scalar parameter. -/
theorem frame_motion_iff (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (induce o k xs)) (hP : admissible C T xs k P)
    (hh : parameter_direction C P H) :
    frame_motion C P T A a ↔ ∃ D ∈ C.g, P.map D ≤ P ∧ A = ⁅D,T⁆ + a • H := by
  have hz := hP.2.2.1
  rw [subtract_parameter ht hz hh]
  constructor
  · rintro ⟨hg,ha,hm⟩
    obtain ⟨D,hd,hs,h⟩ := central_frame hp hk h₂ he ht hc hP hg ha hm
    exact ⟨D,hd,hs,sub_eq_iff_eq_add.mp h⟩
  · rintro ⟨D,hd,hs,rfl⟩
    rw [add_sub_cancel_right]
    exact stabilizer_motion ht hz hd hs

/-- The infinitesimal centralizer of a top matrix fixes each
of its complex flags, even in a double fibre. -/
theorem centralizer_fixes (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (induce o k xs)) (hP : admissible C T xs k P)
    (hd : D ∈ C.g) (hz : ⁅D,T⁆ = 0) : P.map D ≤ P := by
  have hcomm : Commute D T := sub_eq_zero.mp hz
  refine flag_rigidity hp hk h₂ he ht hc hP ⟨hd,?_,?_⟩
  · intro u hu
    rw [← mul_apply_eq_comp,← hcomm.eq,mul_apply_eq_comp,mem_ker.mp (hP.2.2.1 hu),map_zero]
  · intro z _ _
    rw [← mul_apply_eq_comp,← mul_apply_eq_comp,(hcomm.pow_right _).eq,sub_self]
    exact Submodule.zero_mem _

end BMSZ.Orbit.Eigenflag
