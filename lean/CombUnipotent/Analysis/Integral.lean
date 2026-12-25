import CombUnipotent.Analysis.Radial

/-!
# The integrated oscillator estimate and the double integral

We work after Cartan integration. Chamber indicators can be included in the
integrands. The norm inequalities below are before any cancellation, so the same
argument bounds the integral of the absolute value.
-/

noncomputable section
namespace BMSZ.Analysis
open Real MeasureTheory Filter

variable {n m : ℕ} {C d T A : ℝ}

/-- A uniform integral bound for an arbitrary coefficient dominated by the
translated product kernel. -/
theorem integrate_radial (f : Coord m → ℂ) (hf : AEStronglyMeasurable f volume)
    (k : ℕ) (hC : 0 ≤ C) (hd : 0 < d) (hT : 0 ≤ T)
    (h : ∀ r, ‖f r‖ ≤ C * poly k r * exp (A - d * excess T r)) :
    Integrable f ∧
    (∫ r, ‖f r‖) ≤ C * radialConst k m d * (1 + T) ^ ((k + 1) * m) * exp A := by
  obtain ⟨hi, hb⟩ := radial_integral k m hd hT
  have hp := mul_nonneg hC (exp_pos A).le
  have hm (r : Coord m) : ‖f r‖ ≤ C * exp A * radial k d T r := by
    refine (h r).trans_eq ?_
    rw [sub_eq_add_neg, exp_add, radial, neg_mul]
    ring
  have hfi := (hi.const_mul _).mono' hf (Eventually.of_forall hm)
  refine ⟨hfi, (integral_mono hfi.norm (hi.const_mul _) hm).trans ?_⟩
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hb hp).trans_eq (by ring)

/-- A growth estimate for the first lift. The bound controls the absolute integral,
including at D = δ. It does not extract a pure power of Ψ. -/
theorem lift_absolute (f : Coord m → ℂ) (hf : AEStronglyMeasurable f volume)
    (k : ℕ) (t : Coord n) {a b δ N N' ν ν' μ D : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hδ : b = a * δ)
    (hD : D = μ + N - ν') (hd : 0 < D) (hC : 0 ≤ C)
    (h : ∀ r, ‖f r‖ ≤ C * poly k r *
      exp (joint a b N N' t r + growth a b ν' μ r + 2 * rho a b ν' r)) :
    Integrable f ∧
    (∫ r, ‖f r‖) ≤ C * radialConst k m (a * D) * poly ((k + 1) * m) t *
      exp (growth a b ν (N' - ν - loss δ D) t) := by
  apply integrate_radial f hf k hC (mul_pos ha hd) (mass_nonneg t)
  intro r
  exact (h r).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (first_exponent t r ha hb hδ hD hd)) (mul_nonneg hC (poly_nonneg k r)))

/-- The second margin accounts for the loss of the first growth bound. -/
theorem double_absolute (f : Coord n → Coord m → ℂ)
    (hf : StronglyMeasurable (Function.uncurry f)) (k l : ℕ)
    {a b δ N N' N'' ν ν' μ D : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hδ : b = a * δ)
    (hD : D = μ + N - ν') (hd : 0 < D) (hC : 0 ≤ C)
    (hmargin : loss δ D < N' + N'' - 2 * ν)
    (h : ∀ t r, ‖f t r‖ ≤ C * poly l t * poly k r *
      exp (joint a b N N' t r + growth a b ν' μ r + 2 * rho a b ν' r -
        a * N'' * mass t + 2 * rho a b ν t)) :
    Integrable (Function.uncurry f) (volume.prod volume) ∧
      (∫ t, ∫ r, f t r) = ∫ r, ∫ t, f t r := by
  let η := N' - ν - loss δ D
  let e := a * (η + N'' - ν)
  have he : 0 < e := mul_pos ha (by unfold η; linarith)
  have inner (t : Coord n) : Integrable (f t) ∧
      (∫ r, ‖f t r‖) ≤ C * poly l t * radialConst k m (a * D) *
        (1 + mass t) ^ ((k + 1) * m) * exp (-e * mass t) := by
    have hmeas : StronglyMeasurable (f t) :=
      hf.comp_measurable (measurable_const.prodMk measurable_id)
    refine integrate_radial (f t) hmeas.aestronglyMeasurable k
      (mul_nonneg hC (poly_nonneg l t)) (mul_pos ha hd) (mass_nonneg t) ?_
    intro r
    refine (h t r).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_)
      (mul_nonneg (mul_nonneg hC (poly_nonneg l t)) (poly_nonneg k r)))
    have ht := first_exponent (N' := N') (ν := ν) t r ha hb hδ hD hd
    have hs := second_exponent (a := a) (ν := ν) (η := η) (N'' := N'') t hb
    unfold e
    unfold η at *
    linarith only [ht, hs]
  have hi : Integrable (Function.uncurry f) (volume.prod volume) := by
    rw [integrable_prod_iff hf.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun t ↦ (inner t).1, ?_⟩
    have hg := (poly_exp_integrable (l + (k + 1) * m) he n).const_mul
      (C * radialConst k m (a * D))
    apply hg.mono' hf.norm.integral_prod_right'.aestronglyMeasurable
    filter_upwards with t
    change ‖∫ r, ‖f t r‖‖ ≤ _
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    refine (inner t).2.trans_eq ?_
    simp only [poly, pow_add]
    ring
  exact ⟨hi, integral_integral_swap hi⟩

end BMSZ.Analysis
