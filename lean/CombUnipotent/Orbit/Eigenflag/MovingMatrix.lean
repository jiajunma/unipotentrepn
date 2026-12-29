import CombUnipotent.Orbit.Eigenflag.OrbitParameters

/-! # Projected variation of the moving matrix is an invertible shear -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}

variable {r : (V ⧸ P) →ₗ[ℂ] V} {Q : Submodule ℂ V} {w : P →ₗ[ℂ] V ⧸ P}

variable {H : Module.End ℂ V} {d : Parameters C T →ₗ[ℂ] Module.End ℂ V}
  {σ : Type*} {e : Parameters C T ≃ₗ[ℂ] (σ → ℂ)} {a : σ → TrivSqZeroExt ℂ ℂ}

/-- Conjugation contributes the prescribed orbit direction
and the fixed-flag pencil contributes the scalar times H. -/
theorem moving_matrix_variation [Finite σ] (e : Parameters C T ≃ₗ[ℂ] (σ → ℂ))
    (H : Module.End ℂ V) (hd : lifts_directions C T d)
    (hx : local_point a) (ha : ∀ i, (a i).fst = 0) :
    variation e a (moving_matrix T H d)
      ((affine_direction e a).1.val + (affine_direction e a).2 • H) := by
  have hs := variation.linear e ha (LinearMap.snd ℂ (orbit_directions C T) ℂ)
  have hp := (variation.const e a T).add (hs.smul (variation.const e a H))
  have hm := (motion_variation e d hx ha).conjugated hp (motion_zero d) hx ha
  simp only [map_zero,zero_smul,add_zero,zero_add,(hd _).2] at hm
  exact hm

theorem moving_matrix_regular [Finite σ] (e : Parameters C T ≃ₗ[ℂ] (σ → ℂ))
    (H : Module.End ℂ V) (hd : lifts_directions C T d) :
    regular_vector e (moving_matrix T H d) :=
  (moving_matrix_variation e H hd (local_point.zero σ) (fun _ ↦ rfl)).regular

/-- Projection of the variation is a shear with the scalar
coordinate unchanged. -/
def parameter_shear (p : Module.End ℂ V →ₗ[ℂ] orbit_directions C T) (H : Module.End ℂ V)
    (y : Parameters C T) : Parameters C T :=
  (y.1 + y.2 • p H,y.2)

omit [FiniteDimensional ℂ V] in
theorem parameter_shear_injective (p : Module.End ℂ V →ₗ[ℂ] orbit_directions C T)
    (H : Module.End ℂ V) : Function.Injective (parameter_shear p H) := by
  rintro ⟨u,s⟩ ⟨v,t⟩ he
  obtain ⟨h,rfl⟩ := Prod.mk.inj he
  exact Prod.ext (add_right_cancel h) rfl

end BMSZ.Orbit.Eigenflag
