import CombUnipotent.Orbit.Eigenflag.PolynomialCompletion
import CombUnipotent.Orbit.Eigenflag.PolynomialChart

/-! # The completed coordinate chart on polynomial equations -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

variable {K A B : Type*} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
  {f : A →ₐ[K] B} {p : B →ₐ[K] K}

open MvPowerSeries

variable {σ : Type*}

variable {τ : Type*}

variable {P : Set (MvPolynomial σ K)}
  {W : τ → MvPolynomial σ K} {z : σ → MvPowerSeries τ K}

open AdicCompletion

/-- The completed coordinate chart for a family with the two
tangent tests. On each generator the inverse of the graph
parameterization is the class of the proposed polynomial. -/
theorem completed_equation_chart [Finite σ] [Finite τ]
    (hw : ∀ i, MvPolynomial.aeval (fun _ ↦ (0:K)) (W i) = 0)
    (hz : ∀ i, constantCoeff (z i) = 0)
    (he : ∀ a ∈ P, MvPolynomial.aeval z a = 0)
    (ht : ∀ a b, polynomial_velocity P a → polynomial_velocity P b →
      (∀ i, MvPolynomial.aeval a (W i) = MvPolynomial.aeval b (W i)) → a = b)
    (hr : ∀ u v : MvPowerSeries τ K →ₐ[K] TrivSqZeroExt K K,
      (∀ a, (u a).fst = origin τ K a) → (∀ a, (v a).fst = origin τ K a) →
      (∀ i, u (MvPolynomial.aeval z (W i)) = v (MvPolynomial.aeval z (W i))) →
      ∀ j, u (X j) = v (X j)) :
    ∃ e : MvPowerSeries τ K ≃ₐ[K]
        AdicCompletion (variable_ideal P) (MvPolynomial σ K ⧸ Ideal.span P),
      ∀ i, e (X i) = of _ _ (Ideal.Quotient.mk _ (W i)) := by
  obtain ⟨g,hg⟩ := polynomial_chart hw hz he ht hr
  obtain ⟨d,hd⟩ := polynomial_completion P
  refine ⟨g.trans d.symm,fun i ↦ ?_⟩
  apply d.injective
  rw [AlgEquiv.trans_apply,d.apply_symm_apply,hg,hd]
  rfl

end BMSZ.Orbit.Eigenflag
