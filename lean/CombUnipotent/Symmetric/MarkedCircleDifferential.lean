import CombUnipotent.Symmetric.MarkedMatrixVelocity

/-! # Differentiating the partner equations on the compact torus -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open scoped ComplexConjugate

theorem constant_pair {f g : ℝ → ℂ} {a b : ℂ} (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0)
    (hf₀ : f 0 = 1) (hg₀ : g 0 = 1) (h : ∀ t, f t * conj (g t) = 1) :
    a + conj b = 0 := by
  have hd : HasDerivAt (fun t ↦ f t * conj (g t)) (a * conj (g 0) + f 0 * conj b) 0 :=
    hf.fun_mul hg.star
  have he : (fun t ↦ f t * conj (g t)) = fun _ ↦ (1 : ℂ) := funext h
  rw [he, hf₀, hg₀, map_one, mul_one, one_mul] at hd
  exact hd.unique (hasDerivAt_const _ _)

theorem circle_derivative {f : ℝ → ℂ} {a : ℂ} (hf : HasDerivAt f a 0)
    (h₀ : f 0 = 1) (h : ∀ t, ‖f t‖ = 1) : a.re = 0 := by
  have he := constant_pair hf hf h₀ h₀ (fun t ↦ by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h, one_pow, Complex.ofReal_one])
  have hr := congrArg Complex.re he
  simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at hr
  linarith

variable {n : ℕ} {x : Marked n} {u : Bool}

theorem curve_directions {c : ℝ → x.torus u} (h₀ : c 0 = 1)
    (hc : ∀ t, c t ∈ x.circleGroup u) {z : Fin n → ℂ}
    (hd : ∀ i, HasDerivAt (fun t ↦ values (c t) i) (z i) 0) :
    z ∈ x.circleDirections u := by
  have h1 (i : Fin n) : values (c 0) i = 1 := by rw [h₀]; rfl
  rw [mem_circleDirections]
  refine ⟨?_, fun i ↦ circle_derivative (hd i) (h1 i) (fun t ↦ hc t i)⟩
  intro i
  cases u
  · have he : (fun t ↦ values (c t) (x.partner i)) = fun t ↦ conj (values (c t) i) :=
      funext fun t ↦ values_partner (c t) i
    have hp := hd (x.partner i)
    rw [he] at hp
    exact hp.unique (hd i).star
  · apply eq_neg_of_add_eq_zero_left
    exact constant_pair (hd (x.partner i)) (hd i) (h1 _) (h1 _) fun t ↦ by
      rw [values_partner, ite_eq_left rfl]
      exact inv_mul_cancel₀ (by simpa using values_ne (c t) i)

end BMSZ.Counting.Symmetric.Marked
