import CombUnipotent.Orbit.Eigenflag.ExpandAtZero

/-! # Coordinate tests on polynomial equations and a formal family -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
  {f : A →ₐ[K] B} {p : B →ₐ[K] K}

open MvPowerSeries

variable {σ : Type*}

variable {τ : Type*}

variable {P : Set (MvPolynomial σ K)}
  {W : τ → MvPolynomial σ K} {z : σ → MvPowerSeries τ K}

/-- The graph criterion on the original polynomial equations.
Only their values on the indicated family and on pointed
dual-number tuples are used. -/
theorem polynomial_chart [Finite σ] [Finite τ]
    (hw : ∀ i, MvPolynomial.aeval (fun _ ↦ (0:K)) (W i) = 0)
    (hz : ∀ i, constantCoeff (z i) = 0)
    (he : ∀ a ∈ P, MvPolynomial.aeval z a = 0)
    (ht : ∀ a b, polynomial_velocity P a → polynomial_velocity P b →
      (∀ i, MvPolynomial.aeval a (W i) = MvPolynomial.aeval b (W i)) → a = b)
    (hr : ∀ u v : MvPowerSeries τ K →ₐ[K] TrivSqZeroExt K K,
      (∀ a, (u a).fst = origin τ K a) → (∀ a, (v a).fst = origin τ K a) →
      (∀ i, u (MvPolynomial.aeval z (W i)) = v (MvPolynomial.aeval z (W i))) →
      ∀ j, u (X j) = v (X j)) :
    ∃ e : MvPowerSeries τ K ≃ₐ[K] MvPowerSeries σ K ⧸
      Ideal.span (expand_at_zero σ K '' P),
      ∀ i, e (X i) = Ideal.Quotient.mkₐ K _ (expand_at_zero σ K (W i)) := by
  apply equation_chart (w := fun i ↦ expand_at_zero σ K (W i)) _ hz
  · intro r h
    obtain ⟨a,ha,rfl⟩ := h
    rw [expand_solution,he _ ha]
  · intro u v hu hv h j
    apply congrFun (ht _ _ (polynomial_velocity_of_dual hu)
      (polynomial_velocity_of_dual hv) ?_) j
    intro i
    simpa only [expand_apply] using h i
  · simpa only [expand_solution] using hr
  · intro i
    rw [expand_point,hw]

end BMSZ.Orbit.Eigenflag
