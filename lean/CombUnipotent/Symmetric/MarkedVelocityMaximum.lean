import CombUnipotent.Symmetric.MarkedVelocitySpace

/-! # A real expanding direction cannot occur in a compact matrix subgroup -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module Complexification

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℂ V]
  {ρ : G →* V ≃ₗ[ℂ] V} {φ : G →* ℂ} {K : Subgroup G} {X : End ℂ V} {n : ℕ}
  (B : Basis (Fin n) ℂ V)
  (hc : Continuous fun g ↦ Frame.coordinates B (ρ g)) (hk : IsCompact (K : Set G))

include hc hk

theorem compact_no_expansion (h : Velocity ρ φ K X) {v : V} (hv : X v = v) : v = 0 := by
  by_contra hne
  obtain ⟨ℓ, hn⟩ := dual_normalize B hne
  obtain ⟨g, hg, hp, hm⟩ :=
    exists_positive_max hk v ℓ hn (continuous_coefficient B hc v ℓ)
  obtain ⟨c, _, h₀, hK, _, hd⟩ := h
  have he := hd v (ℓ.comp (ρ g).toLinearMap)
  rw [hv] at he
  apply hp.ne'
  apply real_deriv_zero he
  intro t
  change (ℓ (ρ g (ρ (c t) v))).re ≤ (ℓ (ρ g (ρ (c 0) v))).re
  have h1 (w : V) : (1 : V ≃ₗ[ℂ] V) w = w := rfl
  rw [h₀, map_one, h1, ← LinearEquiv.mul_apply, ← map_mul]
  exact hm _ (K.mul_mem hg (hK t))

theorem compact_real_eigenvalue (h : Velocity ρ φ K X) {v : V} {r : ℝ} (hr : r ≠ 0)
    (he : X v = (r : ℂ) • v) : v = 0 := by
  apply compact_no_expansion B hc hk (h.rescale r⁻¹)
  rw [LinearMap.smul_apply, he, Complex.ofReal_inv, inv_smul_smul₀ (by exact_mod_cast hr)]

variable [ContinuousMul G]

theorem compact_real_form {R : LieSubalgebra ℝ (End ℂ V)} (hr : IsForm R)
    (hR : ∀ Z, Velocity ρ φ K Z → Z ∈ R) (hx : X ∈ R) (h : X ∈ complexTangent ρ φ K)
    {v : V} {r : ℝ} (h₀ : r ≠ 0) (he : X v = (r : ℂ) • v) : v = 0 :=
  compact_real_eigenvalue B hc hk ((real_velocity_iff B hr hR hx).mp h) h₀ he

end BMSZ.Counting.Symmetric.Marked.Cartan
