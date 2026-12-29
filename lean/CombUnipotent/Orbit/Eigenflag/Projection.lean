import CombUnipotent.Orbit.Eigenflag.TangentSpace

/-! # The differential of the orbit projection and the scalar parameter -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {D A : Module.End ℂ V}

variable {H F : Module.End ℂ V} {a : ℂ}

variable {w : P →ₗ[ℂ] V ⧸ P}

variable {p : Module.End ℂ V →ₗ[ℂ] orbit_directions C T}

/-- A projection used in G6 is arbitrary on a complement
of the orbit directions. -/
def orbit_projection (C : ClassicalSpace V) (T : Module.End ℂ V)
    (p : Module.End ℂ V →ₗ[ℂ] orbit_directions C T) : Prop :=
  ∀ x : orbit_directions C T, p x = x

omit [FiniteDimensional ℂ V] in
theorem projection_exists (C : ClassicalSpace V) (T : Module.End ℂ V) :
    ∃ p, orbit_projection C T p := by
  let W := orbit_directions C T
  obtain ⟨p,hp⟩ := W.subtype.exists_leftInverse_of_injective (ker_eq_bot.mpr W.subtype_injective)
  exact ⟨p,fun u ↦ DFunLike.congr_fun hp u⟩

/-- The differential sends a tangent triple to the projected
matrix velocity and the scalar velocity. -/
def coordinate_map (P : Submodule ℂ V) (H : Module.End ℂ V)
    (p : Module.End ℂ V →ₗ[ℂ] orbit_directions C T) :
    tangent_space C T P H →ₗ[ℂ] (orbit_directions C T × ℂ) where
  toFun z := (p z.val.1,z.val.2.1)
  map_add' x y := by simp
  map_smul' a x := by simp

omit [FiniteDimensional ℂ V] in
theorem coordinates_onto (P : Submodule ℂ V) (H : Module.End ℂ V)
    (hr : orbit_projection C T p) : Function.Surjective (coordinate_map P H p) := by
  rintro ⟨u,a⟩
  let v := u - a • p H
  obtain ⟨D,hd,he⟩ := mem_directions.mp v.prop
  have hz : (v.val + a • H,a,plane_velocity P D) ∈ tangent_space C T P H :=
    tangent_space_mem.mpr ⟨D,hd,by rw [he],rfl⟩
  refine ⟨⟨_,hz⟩,?_⟩
  change (p (v.val + a • H),a) = _
  rw [map_add,hr v,map_smul]
  exact Prod.ext (sub_add_cancel _ _) rfl

end BMSZ.Orbit.Eigenflag
