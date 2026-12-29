import CombUnipotent.Orbit.Eigenflag.FlagFamily

/-! # Landing in the incidence and varying all projected coordinates -/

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

theorem flag_family_incidence [Finite σ] (e : Parameters C T ≃ₗ[ℂ] (σ → ℂ))
    (h : quotient_section P r) (ht : T ∈ C.g) (hp : admissible C T xs k P)
    (hh : parameter_direction C P H) (hd : lifts_directions C T d)
    (hR : lie_retraction C R) :
    near_zero e (fun y ↦ flag_family h H d R y ∈ chart_points C T xs k h) := by
  have hm := moving_incidence e ht hp hh hd
  have hv := (motion_regular e d).near_graph (motion_zero d) h
  refine (hm.and hv).mono (fun y hy ↦ ?_)
  change incidence C xs k (T + (R (moving_matrix T H d y - T)).val) y.2
    (graph_plane h (plane_coordinate h (motion d y)))
  rw [hR _ (C.g.sub_mem hy.1.1 ht),add_sub_cancel,← hy.2]
  exact hy.1

omit [FiniteDimensional ℂ V] in
theorem lie_retraction.projection (hR : lie_retraction C R)
    (ht : T ∈ C.g) {q : C.g →ₗ[ℂ] orbit_directions C T}
    (hq : ∀ u : orbit_directions C T, q ⟨u,directions_le ht u.prop⟩ = u) :
    orbit_projection C T (q ∘ₗ R) := by
  intro u
  exact (congrArg q (Subtype.ext (hR _ (directions_le ht u.prop)))).trans (hq u)

theorem flag_family_variation [Finite σ] (e : Parameters C T ≃ₗ[ℂ] (σ → ℂ))
    (h : quotient_section P r) (H : Module.End ℂ V)
    (ht : T ∈ C.g) (hd : lifts_directions C T d)
    (hR : lie_retraction C R) {q : C.g →ₗ[ℂ] orbit_directions C T}
    (hq : ∀ u : orbit_directions C T, q ⟨u,directions_le ht u.prop⟩ = u) :
    first_variation e (fun y ↦ chart_projection P q (flag_family h H d R y))
      (parameter_shear (q ∘ₗ R) H) :=
  projected_family_variation e H hd (hR.projection ht hq)

end BMSZ.Orbit.Eigenflag
