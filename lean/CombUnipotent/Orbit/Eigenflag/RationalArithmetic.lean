import CombUnipotent.Orbit.Eigenflag.RationalValue

/-! # Arithmetic and vanishing of rational germs -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open MvPolynomial

variable {σ τ : Type*} {E : Type*} [AddCommGroup E] [Module ℂ E]
  {e : E ≃ₗ[ℂ] (σ → ℂ)} {R A : Type*} [CommRing R] [Algebra ℂ R]
  [CommRing A] [Algebra ℂ A] {x : σ → R} {f g : E → ℂ} {b c : R}

theorem rational_value.polynomial (e : E ≃ₗ[ℂ] (σ → ℂ)) (x : σ → R)
    (p : MvPolynomial σ ℂ) : rational_value e x (fun y ↦ aeval (e y) p) (aeval x p) :=
  ⟨p,1,by simp,near_zero.all (fun _ ↦ by simp),by simp⟩

theorem rational_value.constant (e : E ≃ₗ[ℂ] (σ → ℂ)) (x : σ → R)
    (d : ℂ) : rational_value e x (fun _ ↦ d) (algebraMap ℂ R d) := by
  simpa only [aeval_C,show algebraMap ℂ ℂ d = d from rfl] using
    rational_value.polynomial e x (C d)

theorem rational_value.coord (e : E ≃ₗ[ℂ] (σ → ℂ)) (x : σ → R)
    (i : σ) : rational_value e x (fun y ↦ e y i) (x i) := by
  simpa only [aeval_X] using rational_value.polynomial e x (X i)

theorem rational_value.zero_on (h : rational_value e x f b) (hx : local_point x)
    (k : near_zero e (fun y ↦ f y = 0)) : b = 0 := by
  have hv : rational_value e x (fun _ ↦ 0) 0 := by
    simpa only [map_zero] using rational_value.constant e x 0
  exact rational_value.unique hx (h.congr k) hv

theorem rational_value.add (h : rational_value e x f b) (k : rational_value e x g c) :
    rational_value e x (fun y ↦ f y + g y) (b+c) := by
  obtain ⟨p,q,hq,he,hu⟩ := h
  obtain ⟨s,t,ht,hf,hv⟩ := k
  refine ⟨t*p + q*s,q*t,by rw [map_mul]; exact mul_ne_zero hq ht,?_,?_⟩
  · refine (he.and hf).mono (fun y hy ↦ ?_)
    rw [map_add,map_mul,map_mul,map_mul,← hy.1,← hy.2]
    ring
  · rw [map_add,map_mul,map_mul,map_mul,← hu,← hv]
    ring

theorem rational_value.mul (h : rational_value e x f b) (k : rational_value e x g c) :
    rational_value e x (fun y ↦ f y * g y) (b*c) := by
  obtain ⟨p,q,hq,he,hu⟩ := h
  obtain ⟨s,t,ht,hf,hv⟩ := k
  refine ⟨p*s,q*t,by rw [map_mul]; exact mul_ne_zero hq ht,?_,?_⟩
  · refine (he.and hf).mono (fun y hy ↦ ?_)
    rw [map_mul,map_mul,← hy.1,← hy.2]
    ring
  · rw [map_mul,map_mul,← hu,← hv]
    ring

end BMSZ.Orbit.Eigenflag
