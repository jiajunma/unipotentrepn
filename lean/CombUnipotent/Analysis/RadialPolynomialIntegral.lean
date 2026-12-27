import CombUnipotent.Analysis.RadialPolynomialGeometry

/-!
# The full polynomial integrability assertion of Construction Lemma 6.4
-/

noncomputable section
namespace BMSZ.Analysis.RadialPolynomial
open MeasureTheory MvPolynomial

variable {n : ℕ} {G σ : Type*} [MeasurableSpace G] {dg : Measure G}
  {c μ b ν : ℝ} {Ξ J : Coord n → ℝ}

/-- One factor for the product test. We absorb the polynomial into the
first bounded function and keep the second factor equal to Ξ. -/
theorem polynomial_bounded (P : MvPolynomial (Fin n) ℝ)
    (hΞ : ∀ t, 0 ≤ Ξ t) (c μ : ℝ) :
    IsBounded c μ Ξ (fun t ↦ |eval t P| * psi c t ^ μ * Ξ t) := by
  obtain ⟨A,k,hA,h⟩ := invariant_bound P
  exact ⟨A,k,hA,fun t ↦ mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (h t) (Real.rpow_pos_of_pos (psi_pos _ _) _).le) (hΞ t)⟩

/-- The radial integrability statement, even for a signed polynomial. -/
theorem polynomial_integrable (T : Cartan dg J)
    (Y : Density (c/2) b ν J) (H : HC (c/2) b ν Ξ)
    (hc : 0 < c) (hμ : 0 < μ)
    (hm : Measurable T.coord) (hΞ : Measurable (fun g ↦ Ξ (T.coord g)))
    (P : MvPolynomial (Fin n) ℝ) :
    Integrable (fun g ↦ eval (T.coord g) P * psi c (T.coord g) ^ μ *
      Ξ (T.coord g) ^ 2) dg := by
  have hψ : Measurable (fun g ↦ psi c (T.coord g) ^ μ) := by
    unfold psi
    fun_prop
  have hp : Measurable (fun g ↦ eval (T.coord g) P) := (continuous_eval P).measurable.comp hm
  have hf : Measurable (fun g ↦ eval (T.coord g) P * psi c (T.coord g) ^ μ *
      Ξ (T.coord g) ^ 2) := (hp.mul hψ).mul (hΞ.pow_const 2)
  have hi : Integrable (fun g ↦ ((eval (T.coord g) P * psi c (T.coord g) ^ μ *
      Ξ (T.coord g) ^ 2 : ℝ) : ℂ)) dg := by
    refine haar_two T Y H hc (polynomial_bounded P (fun t ↦ (H.pos t).le) c μ)
      (xi_bounded hc.le H) (fun t ↦ (H.pos t).le) (M := 0) (by simpa using hμ)
      _ (Complex.continuous_ofReal.measurable.comp hf).aestronglyMeasurable
      (A := 1) zero_le_one ?_
    intro g
    simp only [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (Ξ (T.coord g))),
      abs_of_pos (Real.rpow_pos_of_pos (psi_pos _ _) μ),mul_zero,zero_mul,
      Real.exp_zero, one_mul]
    exact le_of_eq (by ring)
  exact hi.re

/-- Construction Lemma 6.4. Only the restriction to the split Cartan needs
to be measurable in group coordinates. Polynomiality of f is on the entire
real tangent space. Positivity of f is unnecessary for this assertion. -/
theorem lemma_6_4 (T : Cartan dg J)
    (Y : Density (c/2) b ν J) (H : HC (c/2) b ν Ξ)
    (hc : 0 < c) (hμ : 0 < μ)
    (hm : Measurable T.coord) (hΞ : Measurable (fun g ↦ Ξ (T.coord g)))
    {d : Geometry T.coord σ} {f : G → ℝ} (hr : Radial T.coord f) (hp : PolynomialOn d f) :
    Integrable (fun g ↦ f g * psi c (T.coord g) ^ μ * Ξ (T.coord g) ^ 2) dg := by
  obtain ⟨P,hP⟩ := hp.restrict hr
  simp only [hP]
  exact polynomial_integrable T Y H hc hμ hm hΞ P

end BMSZ.Analysis.RadialPolynomial
