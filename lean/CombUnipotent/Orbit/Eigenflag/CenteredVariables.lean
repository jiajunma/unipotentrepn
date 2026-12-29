import CombUnipotent.Orbit.Eigenflag.ProjectiveImage
import CombUnipotent.Orbit.Eigenflag.RegularSpecialization

/-! # Relative polynomials in translated affine coordinates -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open MvPolynomial

variable {τ σ : Type}
  {x : MvPolynomial τ ℂ →ₐ[ℂ] ℂ} {z : σ → ℂ}
  {S : Set ((MvPolynomial τ ℂ →ₐ[ℂ] ℂ) × (σ → ℂ))}

/-- Center both the base variables and the projective variables
at an ordinary point, working in the relative polynomial ring. -/
def centered_variables (x : MvPolynomial τ ℂ →ₐ[ℂ] ℂ) (z : σ → ℂ) :
    τ ⊕ σ → MvPolynomial σ (MvPolynomial τ ℂ)
  | .inl i => C (X i) - C (C (x (X i)))
  | .inr j => X j - C (C (z j))

def point_difference (x y : MvPolynomial τ ℂ →ₐ[ℂ] ℂ) (z w : σ → ℂ) : τ ⊕ σ → ℂ
  | .inl i => y (X i) - x (X i)
  | .inr j => w j - z j

theorem centered_eval (x y : MvPolynomial τ ℂ →ₐ[ℂ] ℂ) (z w : σ → ℂ)
    (p : MvPolynomial (τ ⊕ σ) ℂ) :
    cone_eval y w (aeval (centered_variables x z) p) = aeval (point_difference x y z w) p := by
  have he : (fun i ↦ cone_eval y w (centered_variables x z i)) = point_difference x y z w := by
    funext i
    cases i <;> simp only [centered_variables,point_difference,map_sub,
      cone_eval_C,cone_eval_X,MvPolynomial.algHom_C] <;> rfl
  rw [← AlgHom.comp_apply,comp_aeval,he]

theorem point_difference_self (x : MvPolynomial τ ℂ →ₐ[ℂ] ℂ) (z : σ → ℂ) :
    point_difference x x z z = 0 := by
  funext i
  cases i <;> exact sub_self _

end BMSZ.Orbit.Eigenflag
