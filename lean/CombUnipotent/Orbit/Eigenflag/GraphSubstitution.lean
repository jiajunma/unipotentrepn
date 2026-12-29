import CombUnipotent.Orbit.Eigenflag.GraphPolynomial
import CombUnipotent.Orbit.Eigenflag.BackwardPolynomial
import CombUnipotent.Orbit.Eigenflag.RelativeSubstitution

/-! # Both polynomial pullbacks on the two ambient affine spaces -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {L : Fin k → Dual ℂ V} {v : Fin k → V}
  {p : Brackets V k} {Q : Submodule ℂ V}
  {r : (V ⧸ P) →ₗ[ℂ] V} {w : P →ₗ[ℂ] V ⧸ P}


open MvPolynomial

variable {τ σ ι : Type}
  {b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)} {d : Brackets V k ≃ₗ[ℂ] (σ → ℂ)}
  {e : ChartSpace C P ≃ₗ[ℂ] (ι → ℂ)}
  {y : ChartSpace C P}
  {x : MvPolynomial τ ℂ →ₐ[ℂ] ℂ} {z : σ → ℂ}

/-- Substitution along the graph map on all relative polynomials,
including base coefficients. -/
theorem graph_substitution [Finite ι] (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ))
    (d : Brackets V k ≃ₗ[ℂ] (σ → ℂ)) (e : ChartSpace C P ≃ₗ[ℂ] (ι → ℂ))
    (h : quotient_section P r) (v : Fin k → V) :
    ∃ F : MvPolynomial σ (MvPolynomial τ ℂ) →ₐ[ℂ] MvPolynomial ι ℂ, ∀ y q,
      aeval (e y) (F q) =
        cone_eval (aeval (b (graph_base C P y))) (d (graph_tensor h v y.2.2)) q := by
  choose u hu using graph_base_polynomial e b
  choose z hz using graph_tensor_polynomial e h v d
  refine ⟨relative_substitution (aeval u) z,fun y q ↦ ?_⟩
  apply relative_substitution_eval
  · exact eval_substitution u (aeval (e y)) _ fun i ↦ hu i y
  · exact fun i ↦ hz i y

/-- Reverse substitution in every graph polynomial. -/
theorem tensor_substitution [Finite τ] [Finite σ] (b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ))
    (d : Brackets V k ≃ₗ[ℂ] (σ → ℂ)) (e : ChartSpace C P ≃ₗ[ℂ] (ι → ℂ))
    (L : Fin k → Dual ℂ V) :
    ∃ G : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial σ (MvPolynomial τ ℂ), ∀ x z q,
      cone_eval x z (G q) = aeval (e (slice_backward b d P L (x,z))) q := by
  choose u hu using slice_backward_polynomial b d L e
  exact ⟨aeval u,fun x z ↦ eval_substitution u (cone_eval x z) _ fun i ↦ hu i x z⟩

end BMSZ.Orbit.Eigenflag
