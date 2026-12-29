import CombUnipotent.Orbit.Eigenflag.PrincipalOpen

/-! # Unique evaluation of a rational germ in a complex algebra -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open MvPolynomial

variable {σ τ : Type*} {E : Type*} [AddCommGroup E] [Module ℂ E]
  {e : E ≃ₗ[ℂ] (σ → ℂ)} {R A : Type*} [CommRing R] [Algebra ℂ R]
  [CommRing A] [Algebra ℂ A] {x : σ → R} {f g : E → ℂ} {b c : R}

/-- Evaluation at x inverts the functions nonzero at the origin. -/
def local_point (x : σ → R) : Prop :=
  ∀ q : MvPolynomial σ ℂ, aeval (0 : σ → ℂ) q ≠ 0 → IsUnit (aeval x q)

theorem local_point.map (h : local_point x) (φ : R →ₐ[ℂ] A) :
    local_point (fun i ↦ φ (x i)) := by
  intro q hq
  rw [← MvPolynomial.comp_aeval,AlgHom.comp_apply]
  exact (h q hq).map φ

/-- Evaluation of a rational germ at the origin. The same
fraction represents f on a principal open and b over R. -/
def rational_value (e : E ≃ₗ[ℂ] (σ → ℂ)) (x : σ → R) (f : E → ℂ) (b : R) : Prop :=
  ∃ p q : MvPolynomial σ ℂ, aeval (0 : σ → ℂ) q ≠ 0 ∧
    near_zero e (fun y ↦ aeval (e y) q * f y = aeval (e y) p) ∧
    aeval x q * b = aeval x p

theorem rational_value.congr (h : rational_value e x f b)
    (k : near_zero e (fun y ↦ f y = g y)) : rational_value e x g b := by
  obtain ⟨p,q,hq,he,hu⟩ := h
  exact ⟨p,q,hq,(he.and k).mono (fun y hy ↦ by rw [← hy.2,hy.1]),hu⟩

theorem rational_value.map (h : rational_value e x f b) (φ : R →ₐ[ℂ] A) :
    rational_value e (fun i ↦ φ (x i)) f (φ b) := by
  obtain ⟨p,q,hq,he,hu⟩ := h
  refine ⟨p,q,hq,he,?_⟩
  rw [← MvPolynomial.comp_aeval,AlgHom.comp_apply,AlgHom.comp_apply,← map_mul,hu]

/-- Independence of the fraction and the principal open. -/
theorem rational_value.unique (hx : local_point x) (h : rational_value e x f b)
    (k : rational_value e x f c) : b = c := by
  obtain ⟨p,q,hq,he,hu⟩ := h
  obtain ⟨s,t,ht,hf,hv⟩ := k
  have hp : t*p - q*s = 0 := by
    apply near_zero.polynomial (e := e)
    refine (he.and hf).mono (fun y hy ↦ ?_)
    rw [map_sub,map_mul,map_mul,← hy.1,← hy.2,mul_left_comm,sub_self]
  apply (hx q hq).mul_left_cancel
  apply (hx t ht).mul_left_cancel
  have hd := congrArg (aeval x) hp
  rw [map_sub,map_mul,map_mul,map_zero] at hd
  rw [hu,mul_left_comm (aeval x t) (aeval x q),hv]
  exact sub_eq_zero.mp hd

end BMSZ.Orbit.Eigenflag
