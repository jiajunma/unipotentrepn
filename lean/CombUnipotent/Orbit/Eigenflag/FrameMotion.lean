import CombUnipotent.Orbit.Eigenflag.ConstantMiddle

/-! # Removing the scalar parameter in a fixed flag frame -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {D A : Module.End ℂ V}

variable {H F : Module.End ℂ V} {a : ℂ}

/-- Linearized conditions after a moving isometric frame has
returned the flag to its central position. -/
def frame_motion (C : ClassicalSpace V) (P : Submodule ℂ V) (T A : Module.End ℂ V)
    (a : ℂ) : Prop :=
  A ∈ C.g ∧ (∀ u ∈ P, A u = a • u) ∧ middle_minors C P T A

omit [FiniteDimensional ℂ V] in
theorem subtract_parameter (ht : T ∈ C.g) (hk : P ≤ ker T)
    (hh : parameter_direction C P H) :
    frame_motion C P T A a ↔
      A - a • H ∈ C.g ∧ P ≤ ker (A - a • H) ∧ middle_minors C P T (A - a • H) := by
  have hi : a • H ∈ C.g := C.g.smul_mem _ hh.1
  have he : ∀ u ∈ C.B.orthogonal P, A u - (A - a • H) u ∈ P := by
    intro u hu
    rw [LinearMap.sub_apply,sub_sub_cancel,LinearMap.smul_apply]
    exact P.smul_mem _ (hh.2.2 _ hu)
  rw [frame_motion,middle_minors_eq ht hk he]
  have hg : A ∈ C.g ↔ A - a • H ∈ C.g := ⟨fun h ↦ C.g.sub_mem h hi,
    fun h ↦ by simpa only [sub_add_cancel] using C.g.add_mem h hi⟩
  refine and_congr hg (and_congr_left' ?_)
  constructor
  · intro ha u hu
    rw [mem_ker,LinearMap.sub_apply,LinearMap.smul_apply,hh.2.1 _ hu,ha u hu,sub_self]
  · intro hz u hu
    have hx := mem_ker.mp (hz hu)
    rwa [LinearMap.sub_apply,LinearMap.smul_apply,hh.2.1 _ hu,sub_eq_zero] at hx

theorem stabilizer_motion (ht : T ∈ C.g) (hp : P ≤ ker T)
    (hd : D ∈ C.g) (hs : P.map D ≤ P) :
    ⁅D,T⁆ ∈ C.g ∧ P ≤ ker ⁅D,T⁆ ∧ middle_minors C P T ⁅D,T⁆ := by
  have hi : ∀ u ∈ P, D u ∈ P := fun u hu ↦ hs ⟨u,hu,rfl⟩
  refine ⟨C.lie_mem_g hd ht,?_,middle_minors_iff.mpr ?_⟩
  · intro u hu
    rw [mem_ker,Ring.lie_def,LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,
      mem_ker.mp (hp hu),mem_ker.mp (hp (hi u hu)),map_zero,sub_zero]
  · intro i u hu hx
    rw [Ring.lie_def,commutator_power,LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp]
    exact Submodule.sub_mem _ (Submodule.mem_sup_right (hi _ hx))
      (Submodule.mem_sup_left ⟨_,stable_perp hd hi u hu,rfl⟩)

end BMSZ.Orbit.Eigenflag
