import CombUnipotent.Orbit.Eigenflag.AmbientMinors

/-! # A parameter direction for each complex isotropic plane -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {D A : Module.End ℂ V}

variable {H F : Module.End ℂ V} {a : ℂ}

/-- A direction for unit speed in the scalar parameter, with
the flag fixed and constant middle. -/
def parameter_direction (C : ClassicalSpace V) (P : Submodule ℂ V)
    (H : Module.End ℂ V) : Prop :=
  H ∈ C.g ∧ (∀ u ∈ P, H u = u) ∧ ∀ z ∈ C.B.orthogonal P, H z ∈ P

/-- Taking a projection minus its bilinear adjoint realizes the
required direction. No reality condition on the plane is needed. -/
theorem projection_direction (hp : C.Null P) (p : V →ₗ[ℂ] P)
    (hr : ∀ u : P, p u = u) :
    let R := P.subtype ∘ₗ p
    parameter_direction C P (R - C.bilAdjoint C R) := by
  intro R
  have hz (z : V) (h : z ∈ C.B.orthogonal P) : C.bilAdjoint C R z = 0 := by
    apply C.form_ext_right
    intro u
    rw [C.bilAdjoint_spec,map_zero]
    exact h _ (p u).prop
  refine ⟨?_,?_,?_⟩
  · intro x y
    rw [LinearMap.sub_apply,LinearMap.sub_apply,BilinForm.sub_left,map_sub,
      adjoint_left,C.bilAdjoint_spec]
    abel
  · intro u hu
    have h : u ∈ C.B.orthogonal P := fun v hv ↦ hp v hv _ hu
    rw [LinearMap.sub_apply,hz _ h,sub_zero]
    exact congrArg Subtype.val (hr ⟨u,hu⟩)
  · intro u hu
    rw [LinearMap.sub_apply,hz _ hu,sub_zero]
    exact (p u).prop

theorem parameter_exists (hp : C.Null P) : ∃ H, parameter_direction C P H := by
  obtain ⟨p,hp'⟩ := P.subtype.exists_leftInverse_of_injective
    (ker_eq_bot.mpr P.subtype_injective)
  exact ⟨_,projection_direction hp p fun u ↦ DFunLike.congr_fun hp' u⟩

end BMSZ.Orbit.Eigenflag
