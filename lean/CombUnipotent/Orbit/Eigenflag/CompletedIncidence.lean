import CombUnipotent.Orbit.Eigenflag.FamilyIncidence

/-! # Completed local coordinates on the reduced incidence at a top eigenflag -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}

variable {r : (V ⧸ P) →ₗ[ℂ] V} {Q : Submodule ℂ V} {w : P →ₗ[ℂ] V ⧸ P}

variable {σ τ : Type*} [Finite σ] [Finite τ]
  {e : ChartSpace C P ≃ₗ[ℂ] (σ → ℂ)} {v : Parameters C T ≃ₗ[ℂ] (τ → ℂ)}
  {q : C.g →ₗ[ℂ] orbit_directions C T} {W : τ → MvPolynomial σ ℂ}

/-- The equation set for the actual reduced incidence in the
graph coordinates centered at the given flag. -/
def chart_equations (e : ChartSpace C P ≃ₗ[ℂ] (σ → ℂ)) (T : Module.End ℂ V)
    (xs : DualPart) (k : ℕ) (h : quotient_section P r) : Set (MvPolynomial σ ℂ) :=
  vanishing_set e (chart_points C T xs k h)

/-- Formal coordinates at each top eigenflag. The isomorphism
sends every generator to its prescribed projected coordinate. -/
theorem completed_incidence (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (induce o k xs)) (hP : admissible C T xs k P)
    (h : quotient_section P r)
    (hq : ∀ u : orbit_directions C T, q ⟨u,directions_le ht u.prop⟩ = u)
    (hw : linear_model e v (chart_projection P q) W) :
    ∃ g : MvPowerSeries τ ℂ ≃ₐ[ℂ] AdicCompletion (variable_ideal (chart_equations e T xs k h))
        (MvPolynomial σ ℂ ⧸ Ideal.span (chart_equations e T xs k h)),
      ∀ i, g (MvPowerSeries.X i) = AdicCompletion.of _ _ (Ideal.Quotient.mk _ (W i)) := by
  obtain ⟨H,hh⟩ := parameter_exists hP.1
  obtain ⟨d,hd⟩ := lift_directions C T
  obtain ⟨R,hR⟩ := lie_retraction_exists C
  have hr := flag_family_regular v h H hd R
  exact regular_chart hw flag_family_zero
    (fun i ↦ hr (LinearMap.proj i ∘ₗ e.toLinearMap))
    (flag_family_incidence v h ht hP hh hd hR)
    (chart_separation hp hk h₂ he ht hc hP hq hw)
    (flag_family_variation v h H ht hd hR hq)
    (parameter_shear_injective _ _)

end BMSZ.Orbit.Eigenflag
