import CombUnipotent.Orbit.Eigenflag.ExpansionPowers
import CombUnipotent.Orbit.Eigenflag.QuotientCompletion

/-! # The actual completion of the polynomial equation ring -/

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

/-- Ideal of the centered variables in the polynomial
equation ring. It is the point ideal when the equations
vanish at zero. -/
def variable_ideal (P : Set (MvPolynomial σ K)) :
    Ideal (MvPolynomial σ K ⧸ Ideal.span P) :=
  (MvPolynomial.idealOfVars σ K).map (Ideal.Quotient.mk _)

/-- Completion of the polynomial equation ring in the variables
agrees with imposing the original equations on power series.
The isomorphism identifies every polynomial class. -/
theorem polynomial_completion [Finite σ] (P : Set (MvPolynomial σ K)) :
    ∃ e : AdicCompletion (variable_ideal P) (MvPolynomial σ K ⧸ Ideal.span P) ≃ₐ[K]
        MvPowerSeries σ K ⧸ Ideal.span (expand_at_zero σ K '' P),
      ∀ a, e (of _ _ (Ideal.Quotient.mk _ a)) = Ideal.Quotient.mk _ (expand_at_zero σ K a) := by
  have : IsAdicComplete ((MvPolynomial.idealOfVars σ K).map (expand_at_zero σ K).toRingHom)
      (MvPowerSeries σ K) := by rw [expansion_ideal]; infer_instance
  have e := quotient_completion (u := expand_at_zero σ K) expansion_powers (Ideal.span P)
  rw [Ideal.map_span (expand_at_zero σ K).toRingHom P] at e
  exact e

end BMSZ.Orbit.Eigenflag
