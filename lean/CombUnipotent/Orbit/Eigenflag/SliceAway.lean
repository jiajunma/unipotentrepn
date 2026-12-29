import CombUnipotent.Orbit.Eigenflag.CoordinateDenominators
import CombUnipotent.Orbit.Eigenflag.ChartDenominator

/-! # Surjectivity of coordinate rings away from scalar zero -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


open MvPolynomial

variable {τ σ : Type}
  {b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)} {d : Brackets V k ≃ₗ[ℂ] (σ → ℂ)}
  {L : Fin k → Dual ℂ V} {x : MvPolynomial τ ℂ →ₐ[ℂ] ℂ} {z : σ → ℂ}

variable {r s q : MvPolynomial τ ℂ}

/-- On the scalar open all normalized tensor coordinates are in
the image after allowing powers of the two base equations. -/
theorem separates_over.clear [Finite τ] [Finite σ] (h : separates_over T xs b L r)
    (ht : T ∈ C.g) (hs : ∀ x : MvPolynomial τ ℂ →ₐ[ℂ] ℂ, x s = (base_pair b x).2)
    (d : Brackets V k ≃ₗ[ℂ] (σ → ℂ)) (i : σ) :
    ∃ q n, algebraMap (MvPolynomial τ ℂ) (flag_ring T xs b d L) q =
      algebraMap (MvPolynomial τ ℂ) (flag_ring T xs b d L) (r*s) ^ n *
        slice_coordinate T xs b d L i := by
  apply clear_by_power ℂ
  intro x hx
  rw [map_mul,hs] at hx
  exact coordinate_denominator ht h (left_ne_zero_of_mul hx) (right_ne_zero_of_mul hx) i

/-- Pullback from the ambient base to the normalized incidence
is surjective on coordinate rings over the noncentral open. -/
theorem slice_away_surjective [Finite τ] [Finite σ] (ht : T ∈ C.g)
    (h : separates_over T xs b L r)
    (hs : ∀ x : MvPolynomial τ ℂ →ₐ[ℂ] ℂ, x s = (base_pair b x).2)
    (d : Brackets V k ≃ₗ[ℂ] (σ → ℂ)) :
    onto_away (algebraMap (MvPolynomial τ ℂ) (flag_ring T xs b d L)) (r*s) :=
  slice_away_of_coordinates (cone_equations (flag_slice T xs b d L))
    (h.clear ht hs d)

end BMSZ.Orbit.Eigenflag
