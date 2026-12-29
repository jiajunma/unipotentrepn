import CombUnipotent.Orbit.Eigenflag.ProjectedValue

/-! # The completed coordinate ring from a regular family -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open MvPolynomial

variable {σ τ : Type*} {E : Type*} [AddCommGroup E] [Module ℂ E]
  {e : E ≃ₗ[ℂ] (σ → ℂ)} {R A : Type*} [CommRing R] [Algebra ℂ R]
  [CommRing A] [Algebra ℂ A] {x : σ → R} {f g : E → ℂ} {b c : R}

variable {U : Type*} [AddCommGroup U] [Module ℂ U]
  {v : U ≃ₗ[ℂ] (τ → ℂ)} {F : E → U} {S : Set U}

/-- If the projection separates all target dual points and the
projected regular family has injective first variation, the
projected coordinates generate a formal power series ring. -/
theorem regular_chart [Finite σ] [Finite τ]
    {p : U →ₗ[ℂ] E} {W : σ → MvPolynomial τ ℂ} (hw : linear_model v e p W)
    (h₀ : F 0 = 0) (hr : ∀ i, regular e (fun y ↦ v (F y) i))
    (hS : near_zero e (fun y ↦ F y ∈ S))
    (ht : ∀ a b, polynomial_velocity (vanishing_set v S) a →
      polynomial_velocity (vanishing_set v S) b →
      (∀ i, aeval a (W i) = aeval b (W i)) → a = b)
    {D : E → E} (hd : first_variation e (fun y ↦ p (F y)) D)
    (hi : Function.Injective D) :
    ∃ g : MvPowerSeries σ ℂ ≃ₐ[ℂ] AdicCompletion (variable_ideal (vanishing_set v S))
        (MvPolynomial τ ℂ ⧸ Ideal.span (vanishing_set v S)),
      ∀ i, g (MvPowerSeries.X i) = AdicCompletion.of _ _ (Ideal.Quotient.mk _ (W i)) := by
  obtain ⟨z,hz,hc,hs⟩ := regular_expansion h₀ hr hS
  apply completed_equation_chart hw.origin hc hs ht
  intro u w hu hw' h
  have he : (fun j ↦ u (MvPowerSeries.X j)) = (fun j ↦ w (MvPowerSeries.X j)) := by
    apply affine_direction_injective (e := e)
      (fun j ↦ (hu _).trans (MvPowerSeries.constantCoeff_X j))
      (fun j ↦ (hw' _).trans (MvPowerSeries.constantCoeff_X j))
    apply hi
    apply e.injective
    funext i
    exact congrArg TrivSqZeroExt.snd ((variation_on_series hw hz hd hu i).symm.trans
      ((h i).trans (variation_on_series hw hz hd hw' i)))
  exact congrFun he

end BMSZ.Orbit.Eigenflag
