import CombUnipotent.Orbit.Eigenflag.RegularChart

/-! # Inversion of a nonvanishing germ and finite sums -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open MvPolynomial

variable {σ τ : Type*} {E : Type*} [AddCommGroup E] [Module ℂ E]
  {e : E ≃ₗ[ℂ] (σ → ℂ)} {R A : Type*} [CommRing R] [Algebra ℂ R]
  [CommRing A] [Algebra ℂ A] {x : σ → R} {f g : E → ℂ} {b c : R}

theorem rational_value.sub (h : rational_value e x f b) (k : rational_value e x g c) :
    rational_value e x (fun y ↦ f y - g y) (b-c) := by
  obtain ⟨p,q,hq,he,hu⟩ := h
  obtain ⟨s,t,ht,hf,hv⟩ := k
  refine ⟨t*p - q*s,q*t,by rw [map_mul]; exact mul_ne_zero hq ht,?_,?_⟩
  · refine (he.and hf).mono (fun y hy ↦ ?_)
    rw [map_sub,map_mul,map_mul,map_mul,← hy.1,← hy.2]
    ring
  · rw [map_sub,map_mul,map_mul,map_mul,← hu,← hv]
    ring

theorem rational_value.sum {ι : Type*} [Fintype ι] {F : ι → E → ℂ}
    {z : ι → R} (h : ∀ i, rational_value e x (F i) (z i)) :
    rational_value e x (fun y ↦ ∑ i, F i y) (∑ i, z i) := by
  classical
  suffices ∀ s : Finset ι, rational_value e x (fun y ↦ ∑ i ∈ s, F i y) (∑ i ∈ s, z i) from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty,map_zero] using rational_value.constant e x 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem regular.inv (h : regular e f) (hf : f 0 ≠ 0) :
    regular e (fun y ↦ (f y)⁻¹) := by
  have hn := h.nonzero hf
  obtain ⟨p,q,hq,he,h₀⟩ := h
  refine ⟨q,p,h₀ ▸ mul_ne_zero hq hf,?_,?_⟩
  · refine (he.and hn).mono (fun y hy ↦ ?_)
    rw [← hy.1,mul_assoc,mul_inv_cancel₀ hy.2,mul_one]
  · rw [← h₀,mul_assoc,mul_inv_cancel₀ hf,mul_one]

end BMSZ.Orbit.Eigenflag
