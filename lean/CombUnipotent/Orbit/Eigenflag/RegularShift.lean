import CombUnipotent.Orbit.Eigenflag.ShiftedCone
import CombUnipotent.Orbit.Eigenflag.RegularFrameValues

/-! # The two translated blocks are regular functions of the displacement -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open MvPolynomial

variable {τ σ : Type}
  {x : MvPolynomial τ ℂ →ₐ[ℂ] ℂ} {z : σ → ℂ}
  {S : Set ((MvPolynomial τ ℂ →ₐ[ℂ] ℂ) × (σ → ℂ))}

theorem regular_left_shift [Finite τ] [Finite σ] (x : MvPolynomial τ ℂ →ₐ[ℂ] ℂ) :
    regular_vector (LinearEquiv.refl ℂ (τ ⊕ σ → ℂ)) (left_shift x) := by
  let A : (τ ⊕ σ → ℂ) →ₗ[ℂ] (τ → ℂ) := LinearMap.pi fun i ↦ LinearMap.proj (Sum.inl i)
  have he : (left_shift (σ := σ) x) = fun d ↦ (fun i ↦ x (X i)) + A d := rfl
  rw [he]
  exact regular_vector.affine (LinearEquiv.refl ℂ _) _ A

theorem regular_right_shift [Finite τ] [Finite σ] (z : σ → ℂ) :
    regular_vector (LinearEquiv.refl ℂ (τ ⊕ σ → ℂ)) (right_shift z) := by
  let A : (τ ⊕ σ → ℂ) →ₗ[ℂ] (σ → ℂ) := LinearMap.pi fun j ↦ LinearMap.proj (Sum.inr j)
  have he : (right_shift (τ := τ) z) = fun d ↦ z + A d := rfl
  rw [he]
  exact regular_vector.affine (LinearEquiv.refl ℂ _) _ A

theorem left_shift_zero (x : MvPolynomial τ ℂ →ₐ[ℂ] ℂ) :
    left_shift x (0 : τ ⊕ σ → ℂ) = fun i ↦ x (X i) := funext fun _ ↦ add_zero _

theorem right_shift_zero (z : σ → ℂ) :
    right_shift z (0 : τ ⊕ σ → ℂ) = z := funext fun _ ↦ add_zero _

end BMSZ.Orbit.Eigenflag
