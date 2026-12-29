import CombUnipotent.Orbit.Eigenflag.LinearModel

/-! # Principal neighborhoods in complex affine coordinates -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open MvPolynomial

variable {σ τ : Type*} {E : Type*} [AddCommGroup E] [Module ℂ E]
  {e : E ≃ₗ[ℂ] (σ → ℂ)} {R A : Type*} [CommRing R] [Algebra ℂ R]
  [CommRing A] [Algebra ℂ A] {x : σ → R} {f g : E → ℂ} {b c : R}

/-- A condition on a principal open neighborhood of zero. -/
def near_zero (e : E ≃ₗ[ℂ] (σ → ℂ)) (P : E → Prop) : Prop :=
  ∃ q : MvPolynomial σ ℂ, aeval (0 : σ → ℂ) q ≠ 0 ∧
    ∀ y, aeval (e y) q ≠ 0 → P y

theorem near_zero.all {P : E → Prop} (h : ∀ y, P y) : near_zero e P :=
  ⟨1,by simp,fun y _ ↦ h y⟩

theorem near_zero.origin {P : E → Prop} (h : near_zero e P) : P 0 := by
  obtain ⟨q,hq,h⟩ := h
  exact h 0 (by rwa [map_zero])

theorem near_zero.mono {P Q : E → Prop} (h : near_zero e P)
    (k : ∀ y, P y → Q y) : near_zero e Q := by
  obtain ⟨q,hq,h⟩ := h
  exact ⟨q,hq,fun y hy ↦ k y (h y hy)⟩

theorem near_zero.and {P Q : E → Prop} (h : near_zero e P)
    (k : near_zero e Q) : near_zero e (fun y ↦ P y ∧ Q y) := by
  obtain ⟨p,hp,h⟩ := h
  obtain ⟨q,hq,k⟩ := k
  refine ⟨p*q,by rw [map_mul]; exact mul_ne_zero hp hq,?_⟩
  intro y hy
  rw [map_mul] at hy
  exact ⟨h y (left_ne_zero_of_mul hy),k y (right_ne_zero_of_mul hy)⟩

/-- A polynomial vanishing on a principal neighborhood is zero. -/
theorem near_zero.polynomial {p : MvPolynomial σ ℂ}
    (h : near_zero e (fun y ↦ aeval (e y) p = 0)) : p = 0 := by
  obtain ⟨q,hq,h⟩ := h
  have h₀ : p*q = 0 := by
    apply polynomial_ext e
    intro y
    rw [map_mul,map_zero]
    by_cases hy : aeval (e y) q = 0
    · rw [hy,mul_zero]
    rw [h y hy,zero_mul]
  exact (mul_eq_zero.mp h₀).resolve_right (fun he ↦ hq (by rw [he,map_zero]))

end BMSZ.Orbit.Eigenflag
