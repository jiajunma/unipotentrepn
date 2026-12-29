import CombUnipotent.Orbit.Eigenflag.RationalArithmetic

/-! # Regularity, polynomial substitution and nonvanishing near the origin -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open MvPolynomial

variable {σ τ : Type*} {E : Type*} [AddCommGroup E] [Module ℂ E]
  {e : E ≃ₗ[ℂ] (σ → ℂ)} {R A : Type*} [CommRing R] [Algebra ℂ R]
  [CommRing A] [Algebra ℂ A] {x : σ → R} {f g : E → ℂ} {b c : R}

theorem rational_value.substitute {F : E → τ → ℂ} {z : τ → R}
    (h : ∀ i, rational_value e x (fun y ↦ F y i) (z i)) (p : MvPolynomial τ ℂ) :
    rational_value e x (fun y ↦ aeval (F y) p) (aeval z p) := by
  induction p using MvPolynomial.induction_on with
  | C d =>
    simp only [aeval_C]
    exact rational_value.constant e x d
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,aeval_X]
    exact hp.mul (h i)

theorem rational_value.origin {b' : ℂ} (h : rational_value e (0 : σ → ℂ) f b') :
    b' = f 0 := by
  obtain ⟨p,q,hq,he,hu⟩ := h
  have hg := he.origin
  rw [map_zero] at hg
  exact mul_left_cancel₀ hq (hu.trans hg.symm)

/-- The germ of a function is represented by a fraction
whose denominator is nonzero at the origin. -/
def regular (e : E ≃ₗ[ℂ] (σ → ℂ)) (f : E → ℂ) : Prop :=
  rational_value e (0 : σ → ℂ) f (f 0)

theorem rational_value.regular (h : rational_value e x f b) : regular e f := by
  obtain ⟨p,q,hq,he,_⟩ := h
  exact ⟨p,q,hq,he,by simpa only [map_zero] using he.origin⟩

theorem regular.evaluate (h : regular e f) (hx : local_point x) :
    ∃ b, rational_value e x f b := by
  obtain ⟨p,q,hq,he,_⟩ := h
  obtain ⟨c,hc⟩ := isUnit_iff_exists_inv.mp (hx q hq)
  exact ⟨c * aeval x p,p,q,hq,he,by rw [← mul_assoc,hc,one_mul]⟩

theorem regular.nonzero (h : regular e f) (h₀ : f 0 ≠ 0) :
    near_zero e (fun y ↦ f y ≠ 0) := by
  obtain ⟨p,q,hq,he,hu⟩ := h
  have hp : near_zero e (fun y ↦ aeval (e y) p ≠ 0) :=
    ⟨p,hu ▸ mul_ne_zero hq h₀,fun _ h ↦ h⟩
  exact (he.and hp).mono (fun y hy ↦ right_ne_zero_of_mul (hy.1.symm ▸ hy.2))

end BMSZ.Orbit.Eigenflag
