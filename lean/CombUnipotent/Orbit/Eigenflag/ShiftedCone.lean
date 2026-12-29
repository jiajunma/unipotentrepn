import CombUnipotent.Orbit.Eigenflag.CenteredVariables

/-! # Pointwise specialization of the relative cone in centered coordinates -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open MvPolynomial

variable {τ σ : Type}
  {x : MvPolynomial τ ℂ →ₐ[ℂ] ℂ} {z : σ → ℂ}
  {S : Set ((MvPolynomial τ ℂ →ₐ[ℂ] ℂ) × (σ → ℂ))}

/-- The cone points translated to the given base point and tensor. -/
def shifted_cone (x : MvPolynomial τ ℂ →ₐ[ℂ] ℂ) (z : σ → ℂ)
    (S : Set ((MvPolynomial τ ℂ →ₐ[ℂ] ℂ) × (σ → ℂ))) : Set (τ ⊕ σ → ℂ) :=
  {d | ∃ y w, (y,w) ∈ S ∧ point_difference x y z w = d}

theorem shifted_meets (h : cone_equations S ≤ RingHom.ker (cone_eval x z).toRingHom) :
    meets_origin (LinearEquiv.refl ℂ _) (shifted_cone x z S) := by
  rintro P ⟨q,hq,hp⟩
  by_contra hn
  have he : aeval (centered_variables x z) q ∈ cone_equations S := by
    apply mem_cone_equations.mpr
    intro y w hy
    rw [centered_eval]
    exact by_contra fun hu ↦ hn ⟨_,⟨y,w,hy,rfl⟩,hp _ hu⟩
  have ha : cone_eval x z (aeval (centered_variables x z) q) = 0 := h he
  rw [centered_eval,point_difference_self] at ha
  exact hq ha

def left_shift (x : MvPolynomial τ ℂ →ₐ[ℂ] ℂ) (d : τ ⊕ σ → ℂ) : τ → ℂ :=
  fun i ↦ x (X i) + d (.inl i)

def right_shift (z : σ → ℂ) (d : τ ⊕ σ → ℂ) : σ → ℂ :=
  fun j ↦ z j + d (.inr j)

theorem left_shift_difference (x y : MvPolynomial τ ℂ →ₐ[ℂ] ℂ) (z w : σ → ℂ) :
    left_shift x (point_difference x y z w) = fun i ↦ y (X i) :=
  funext fun _ ↦ add_sub_cancel _ _

theorem right_shift_difference (x y : MvPolynomial τ ℂ →ₐ[ℂ] ℂ) (z w : σ → ℂ) :
    right_shift z (point_difference x y z w) = w :=
  funext fun _ ↦ add_sub_cancel _ _

end BMSZ.Orbit.Eigenflag
