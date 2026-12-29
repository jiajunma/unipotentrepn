import CombUnipotent.Symmetric.MarkedCircleCoordinates

/-! # Continuous lifts of the exponential rays and the derivative of the phase -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module

variable {n : ℕ} {x : Marked n} {u : Bool}

theorem ray_path (v : x.motions u) : Continuous fun t : ℝ ↦ ray (t • v) := by
  apply Frame.continuous_torus
  intro i
  change Continuous fun t : ℝ ↦ Complex.exp (t • v.val i)
  exact (continuous_id.smul continuous_const).cexp

theorem phase_path (v : x.motions true) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Det.phase x (Det.up (r • v)))
      (Complex.exp (t * derivative 1 v) * derivative 1 v) t := by
  simp_rw [Det.phase_up, derivative_smul]
  exact RealTorus.exp_curve (derivative 1 v) t

theorem up_path (v : x.motions true) : Continuous fun t : ℝ ↦ Det.up (t • v) := by
  have hp : Continuous fun t : ℝ ↦ (Det.up (t • v)).val.2 := by
    apply Units.isEmbedding_val₀.continuous_iff.mpr
    exact continuous_iff_continuousAt.mpr fun t ↦ (phase_path v t).continuousAt
  exact ((ray_path v).prodMk hp).subtype_mk fun t ↦ (Det.up (t • v)).property

theorem ordinary_coordinates {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V]
    [Module ℂ V] (ρ : G →* V ≃ₗ[ℂ] V) (φ : G →* ℂ) (B : Basis (Fin n) ℂ V)
    (e : x.torus u →* G) (hc : Continuous e)
    (he : ∀ z i, ρ (e z) (B i) = values z i • B i) (hp : ∀ z, φ (e z) = 1) :
    CircleCoordinates ρ φ ((x.circleGroup u).map e) B x u where
  entries := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, hz, he z⟩
  lift v hv := by
    refine ⟨fun t ↦ e (ray (t • v)), hc.comp (ray_path v), ?_,
      fun t ↦ ⟨_, hv t, rfl⟩, ?_, fun t ↦ he _⟩
    · dsimp only
      rw [zero_smul, ray_zero, map_one]
    · simp_rw [hp]
      exact differentiableAt_const _

end BMSZ.Counting.Symmetric.Marked.Cartan
