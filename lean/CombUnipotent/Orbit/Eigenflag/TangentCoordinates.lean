import CombUnipotent.Orbit.Eigenflag.Projection

/-! # Invertibility of the eigenflag differential at every top flag -/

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

/-- The projection kills no nonzero velocity in the incidence. -/
theorem coordinates_injective (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (induce o k xs)) (hP : admissible C T xs k P)
    (H : Module.End ℂ V) (hr : orbit_projection C T p) :
    Function.Injective (coordinate_map P H p) := by
  suffices ∀ z, coordinate_map P H p z = 0 → z = 0 from
    fun x y h ↦ sub_eq_zero.mp (this (x-y) ((map_sub (coordinate_map P H p) x y).trans (sub_eq_zero.mpr h)))
  rintro ⟨⟨A,a,w⟩,hz⟩ ha
  obtain ⟨D,hd,hA,hw⟩ := tangent_space_mem.mp hz
  change (p A,a) = 0 at ha
  obtain ⟨hx,rfl⟩ := Prod.mk_eq_zero.mp ha
  rw [zero_smul,add_zero] at hA
  have hm : A ∈ orbit_directions C T := mem_directions.mpr ⟨D,hd,hA⟩
  have e : A = 0 := congrArg Subtype.val ((hr ⟨A,hm⟩).symm.trans hx)
  have h₀ := centralizer_fixes hp hk h₂ he ht hc hP hd (hA.symm.trans e)
  rw [zero_plane_velocity.mpr h₀] at hw
  exact Subtype.ext (Prod.ext e (Prod.ext rfl hw))

/-- The differential in G6 is an isomorphism for every choice
of projection onto the orbit tangent and every flag. -/
theorem tangent_coordinates (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (induce o k xs)) (hP : admissible C T xs k P)
    (hh : parameter_direction C P H) (hr : orbit_projection C T p) :
    (∀ A a w, (A,a,w) ∈ tangent_space C T P H ↔ tangent_equations C T P xs A a w) ∧
    Function.Bijective (coordinate_map P H p) :=
  ⟨fun _ _ _ ↦ tangent_space_iff hp hk h₂ he ht hc hP hh,
    coordinates_injective hp hk h₂ he ht hc hP H hr,coordinates_onto P H hr⟩

end BMSZ.Orbit.Eigenflag
