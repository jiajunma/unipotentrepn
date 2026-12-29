import CombUnipotent.Orbit.Eigenflag.RegularBrackets
import CombUnipotent.Orbit.Eigenflag.ConeEvaluation
import CombUnipotent.Orbit.Eigenflag.AffineDirection

/-! # Linear homogeneous coordinates for the normalized flag chart -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open MvPolynomial Module LinearMap

variable {σ τ : Type} {V : Type*} [AddCommGroup V] [Module ℂ V] {k : ℕ}
  {d : Brackets V k ≃ₗ[ℂ] (σ → ℂ)} {L : Fin k → Dual ℂ V}

/-- A relative linear polynomial evaluating a bracket of the
variable Plücker tensor. -/
def bracket_form (τ : Type) [Finite σ] (d : Brackets V k ≃ₗ[ℂ] (σ → ℂ))
    (L : Fin k → Dual ℂ V) : MvPolynomial σ (MvPolynomial τ ℂ) :=
  let _ := Fintype.ofFinite σ
  ∑ i, X i * C (C (d.symm (Pi.basisFun ℂ σ i) L))

theorem bracket_form_degree [Finite σ] :
    (bracket_form τ d L).IsHomogeneous 1 := by
  unfold bracket_form
  let _ := Fintype.ofFinite σ
  apply IsHomogeneous.sum
  intro i _
  rw [mul_comm]
  exact isHomogeneous_C_mul_X _ _

theorem bracket_form_eval [Finite σ] (x : MvPolynomial τ ℂ →ₐ[ℂ] ℂ) (z : σ → ℂ) :
    cone_eval x z (bracket_form τ d L) = d.symm z L := by
  unfold bracket_form
  let _ := Fintype.ofFinite σ
  simp only [map_sum,map_mul,cone_eval_X,cone_eval_C,show ∀ c : ℂ, x (C c) = c from
    fun c ↦ x.commutes c]
  exact linear_coordinate_sum (bracket_functional L ∘ₗ d.symm.toLinearMap) z

end BMSZ.Orbit.Eigenflag
