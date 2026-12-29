import CombUnipotent.Orbit.Eigenflag.MovingIncidence
import CombUnipotent.Orbit.Eigenflag.RegularPlane

/-! # The centered regular family in the affine chart of a top flag -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}

variable {r : (V ⧸ P) →ₗ[ℂ] V} {Q : Submodule ℂ V} {w : P →ₗ[ℂ] V ⧸ P}

variable {H : Module.End ℂ V} {d : Parameters C T →ₗ[ℂ] Module.End ℂ V}
  {σ : Type*} {e : Parameters C T ≃ₗ[ℂ] (σ → ℂ)} {a : σ → TrivSqZeroExt ℂ ℂ}

variable {R : Module.End ℂ V →ₗ[ℂ] C.g} {h : quotient_section P r}

/-- A linear retraction extends the chart formula away from
the principal open where the rational expressions are defined. -/
def lie_retraction (C : ClassicalSpace V) (R : Module.End ℂ V →ₗ[ℂ] C.g) : Prop :=
  ∀ A ∈ C.g, (R A).val = A

omit [FiniteDimensional ℂ V] in
theorem lie_retraction_exists (C : ClassicalSpace V) : ∃ R, lie_retraction C R := by
  obtain ⟨R,hR⟩ := C.g.subtype.exists_leftInverse_of_injective
    (ker_eq_bot.mpr C.g.subtype_injective)
  exact ⟨R,fun A ha ↦ congrArg Subtype.val (DFunLike.congr_fun hR ⟨A,ha⟩)⟩

/-- Centered coordinates of the moving matrix, scalar and flag. -/
def flag_family (h : quotient_section P r) (H : Module.End ℂ V)
    (d : Parameters C T →ₗ[ℂ] Module.End ℂ V) (R : Module.End ℂ V →ₗ[ℂ] C.g)
    (y : Parameters C T) : ChartSpace C P :=
  (R (moving_matrix T H d y - T),y.2,plane_coordinate h (motion d y))

omit [FiniteDimensional ℂ V] in
theorem flag_family_zero : flag_family h H d R 0 = 0 := by
  rw [flag_family,moving_matrix_zero,sub_self,map_zero,Prod.snd_zero,motion_zero,
    plane_coordinate_one]
  rfl

theorem flag_family_regular [Finite σ] (e : Parameters C T ≃ₗ[ℂ] (σ → ℂ))
    (h : quotient_section P r) (H : Module.End ℂ V)
    (hd : lifts_directions C T d) (R : Module.End ℂ V →ₗ[ℂ] C.g) :
    regular_vector e (flag_family h H d R) := by
  have hm := moving_matrix_variation e H hd (local_point.zero σ) (fun _ ↦ rfl)
  have hv := ((hm.sub (variation.const e 0 T)).map R).regular
  have hs := (variation.linear (a := 0) e (fun _ ↦ rfl)
    (LinearMap.snd ℂ (orbit_directions C T) ℂ)).regular
  exact hv.prod (hs.prod ((motion_regular e d).plane (motion_zero d) h))

end BMSZ.Orbit.Eigenflag
