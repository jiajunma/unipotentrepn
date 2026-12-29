import CombUnipotent.Orbit.Eigenflag.ParameterCoordinates
import Mathlib.RingTheory.MvPowerSeries.Order

/-! # The scalar parameter has order one in the completed chart -/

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

/-- The original scalar, represented by any coordinate polynomial,
is a single variable of order one in the completed local ring.
The same isomorphism identifies all the orbit coordinates. -/
theorem completed_parameter (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (induce o k xs)) (hP : admissible C T xs k P)
    (h : quotient_section P r)
    (hq : ∀ u : orbit_directions C T, q ⟨u,directions_le ht u.prop⟩ = u)
    (u : orbit_directions C T ≃ₗ[ℂ] (τ → ℂ)) {s : MvPolynomial σ ℂ}
    (hs : ∀ z, MvPolynomial.aeval (e z) s = z.2.1) :
    ∃ g : MvPowerSeries (Option τ) ℂ ≃ₐ[ℂ]
        AdicCompletion (variable_ideal (chart_equations e T xs k h))
          (MvPolynomial σ ℂ ⧸ Ideal.span (chart_equations e T xs k h)),
      g.symm (AdicCompletion.of _ _ (Ideal.Quotient.mk _ s)) = MvPowerSeries.X none ∧
      (g.symm (AdicCompletion.of _ _ (Ideal.Quotient.mk _ s))).order = 1 ∧
      ∀ (i : τ) (p : MvPolynomial σ ℂ), (∀ z, MvPolynomial.aeval (e z) p = u (q z.1) i) →
        g.symm (AdicCompletion.of _ _ (Ideal.Quotient.mk _ p)) = MvPowerSeries.X (some i) := by
  obtain ⟨w,hw⟩ := linear_model_exists e (parameter_coordinates u) (chart_projection P q)
  obtain ⟨g,hg⟩ := completed_incidence hp hk h₂ he ht hc hP h hq hw
  have h₀ : s = w none :=
    polynomial_ext e (fun z ↦ (hs z).trans (scalar_coordinate u hw z).symm)
  refine ⟨g,?_,?_,?_⟩
  · rw [h₀,← hg,g.symm_apply_apply]
  · rw [h₀,← hg,g.symm_apply_apply,MvPowerSeries.X,
      MvPowerSeries.order_monomial_of_ne_zero one_ne_zero,Finsupp.degree_single,Nat.cast_one]
  · intro i p hp'
    have hi : p = w (some i) :=
      polynomial_ext e (fun z ↦ (hp' z).trans (orbit_coordinate u hw i z).symm)
    rw [hi,← hg,g.symm_apply_apply]

end BMSZ.Orbit.Eigenflag
