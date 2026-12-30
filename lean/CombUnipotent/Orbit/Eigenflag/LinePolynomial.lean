import CombUnipotent.Orbit.Eigenflag.LinearModel
import CombUnipotent.Orbit.Eigenflag.ImageCompletion

/-! # Polynomial restriction to an arbitrary line through the centre -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open MvPolynomial

variable {E : Type*} [AddCommGroup E] [Module ℂ E]
  {τ : Type} {b : E ≃ₗ[ℂ] (τ → ℂ)} {y : E} {f : MvPolynomial τ ℂ}

/-- Polynomial restriction to the straight line with direction y. -/
def line_polynomial (b : E ≃ₗ[ℂ] (τ → ℂ)) (y : E) :
    MvPolynomial τ ℂ →ₐ[ℂ] MvPolynomial Unit ℂ :=
  aeval (fun i ↦ C (b y i) * X ())

theorem line_eval (b : E ≃ₗ[ℂ] (τ → ℂ)) (y : E)
    (u : Unit → ℂ) (f : MvPolynomial τ ℂ) :
    aeval u (line_polynomial b y f) = aeval (b (u () • y)) f := by
  rw [line_polynomial,comp_aeval_apply,map_smul]
  congr 2
  funext i
  simp [mul_comm]

theorem line_eq {z : E} {g : MvPolynomial τ ℂ}
    (h : ∀ a : ℂ, aeval (b (a • y)) f = aeval (b (a • z)) g) :
    line_polynomial b y f = line_polynomial b z g := by
  apply MvPolynomial.funext
  intro u
  rw [← aeval_eq_eval,line_eval,line_eval,h]

theorem line_X (h : ∀ a : ℂ, aeval (b (a • y)) f = a) :
    line_polynomial b y f = X () := by
  apply MvPolynomial.funext
  intro u
  rw [← aeval_eq_eval,line_eval,h,aeval_X]

theorem line_zero (h : ∀ a : ℂ, aeval (b (a • y)) f = 0) :
    line_polynomial b y f = 0 := by
  apply MvPolynomial.funext
  intro u
  rw [← aeval_eq_eval,line_eval,h,_root_.map_zero]

theorem line_point [Finite τ] (b : E ≃ₗ[ℂ] (τ → ℂ)) (y : E) (hf : f ∈ idealOfVars τ ℂ) :
    line_polynomial b y f ∈ idealOfVars Unit ℂ := by
  rw [variables_test] at hf ⊢
  rw [line_eval,zero_smul,_root_.map_zero]
  exact hf

end BMSZ.Orbit.Eigenflag
