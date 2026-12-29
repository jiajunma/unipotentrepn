import CombUnipotent.Orbit.Eigenflag.PlaneCoordinate

/-! # Regularity and the principal open for the normalized plane -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}

variable {r : (V ⧸ P) →ₗ[ℂ] V} {Q : Submodule ℂ V} {w : P →ₗ[ℂ] V ⧸ P}

variable {D A H L : Module.End ℂ V} {E : Type*} [AddCommGroup E] [Module ℂ E]
  {σ : Type*} {e : E ≃ₗ[ℂ] (σ → ℂ)} {a : σ → TrivSqZeroExt ℂ ℂ}

omit [FiniteDimensional ℂ V] in
theorem regular_vector.const (e : E ≃ₗ[ℂ] (σ → ℂ)) (v : V) :
    regular_vector e (fun _ ↦ v) := fun l ↦ regular.constant e (l v)

theorem regular_vector.block {M : E → Module.End ℂ V} (hm : regular_vector e M)
    (h : quotient_section P r) : regular_vector e (fun y ↦ plane_block h (M y)) :=
  (regular_vector.const e (base_projection h)).comp
    (hm.comp (regular_vector.const e P.subtype))

theorem regular_vector.plane {M : E → Module.End ℂ V} (hm : regular_vector e M)
    (h₀ : M 0 = 1) (h : quotient_section P r) :
    regular_vector e (fun y ↦ plane_coordinate h (M y)) := by
  have hu : IsUnit (plane_block h (M 0)) := by rw [h₀,plane_block_one]; exact isUnit_one
  exact (regular_vector.const e P.mkQ).comp
    ((hm.comp (regular_vector.const e P.subtype)).comp ((hm.block h).inverse hu))

theorem regular_vector.near_graph {M : E → Module.End ℂ V} (hm : regular_vector e M)
    (h₀ : M 0 = 1) (h : quotient_section P r) :
    near_zero e (fun y ↦ P.map (M y) = graph_plane h (plane_coordinate h (M y))) := by
  have hu : IsUnit (plane_block h (M 0)) := by rw [h₀,plane_block_one]; exact isUnit_one
  exact ((hm.block h).unit_near hu).mono (fun _ hy ↦ plane_coordinate_spec h hy)

end BMSZ.Orbit.Eigenflag
