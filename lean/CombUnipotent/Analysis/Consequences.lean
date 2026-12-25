import CombUnipotent.Analysis.Haar

/-!
# One-group tests in §§6 and 7

This file isolates the integrals used in the positivity argument and the
restriction of a coefficient to a smaller member of the same family.
-/

noncomputable section
namespace BMSZ.Analysis
open Real MeasureTheory Filter

variable {n m : ℕ} {b c ν μ η M N : ℝ} {Ξ U V J : Coord n → ℝ}
  {G : Type*} [MeasurableSpace G] {dg : Measure G}

/-- The trivial coefficient is (-ν)-bounded. This includes groups of rank zero. -/
theorem trivial_bounded (hc : 0 ≤ c) (hb : 0 ≤ b) (H : HC (c / 2) b ν Ξ) :
    IsBounded c (-ν) Ξ (fun _ ↦ 1) := by
  refine (isBounded_iff hc H).mpr ⟨1, 0, one_pos, fun t ↦ ?_⟩
  simp only [poly, pow_zero, one_mul, one_le_exp_iff]
  unfold growth rho
  linarith [mul_nonneg hb (moment_nonneg t)]

/-- Restriction in Lemma 7.1. A block inclusion pads the tuple by zeros, and
the half-sum parameter increases by M. -/
theorem restrict_bound (hc : 0 ≤ c) (H : HC (c / 2) b ν Ξ)
    {Ξ' F : Coord m → ℝ} (H' : HC (c / 2) b (ν + M) Ξ')
    (h : IsBounded c μ Ξ' F) (ι : Coord n → Coord m)
    (h₁ : ∀ t, mass (ι t) = mass t) (h₂ : ∀ t, moment (ι t) = moment t) :
    IsBounded c (μ + M) Ξ (F ∘ ι) := by
  obtain ⟨C, k, hp, hf⟩ := (isBounded_iff hc H').mp h
  refine (isBounded_iff hc H).mpr ⟨C, k, hp, fun t ↦ (hf (ι t)).trans_eq ?_⟩
  simp only [poly, growth, rho, h₁, h₂]
  congr 1
  congr 1
  ring

theorem xi_bounded (hc : 0 ≤ c) (H : HC (c / 2) b ν Ξ) : IsBounded c 0 Ξ Ξ := by
  refine (isBounded_iff hc H).mpr ⟨H.C, H.k, H.hC, fun t ↦ ?_⟩
  simpa only [growth, mul_zero, zero_mul, zero_sub] using H.upper t

/-- The test behind Lemmas 6.4 and 7.3. An extra factor of dimension M is
allowed, for use with the tensor splitting in the positivity proof. -/
theorem haar_two (T : Cartan dg J) (Y : Density (c / 2) b ν J)
    (H : HC (c / 2) b ν Ξ) (hc : 0 < c)
    (hU : IsBounded c μ Ξ U) (hV : IsBounded c η Ξ V) (hv : ∀ t, 0 ≤ V t)
    (hd : 0 < μ + η + M) (f : G → ℂ) (hf : AEStronglyMeasurable f dg)
    {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ g, ‖f g‖ ≤ A * exp (-(c / 2) * M * mass (T.coord g)) *
      (U (T.coord g) * V (T.coord g))) : Integrable f dg := by
  obtain ⟨C, k, hp, hu⟩ := (isBounded_iff hc.le H).mp hU
  obtain ⟨B, l, hq, hw⟩ := (isBounded_iff hc.le H).mp hV
  apply T.decay Y.nonneg f hf (mul_pos (half_pos hc) hd) (mul_nonneg hA (mul_pos hp hq).le)
    (k + l) (fun t ↦ -(c / 2) * (μ + η + M) * mass t - 2 * rho (c / 2) b ν t)
    (by unfold rho mass moment; fun_prop) _ Y.C
  · intro t
    refine (mul_le_mul_of_nonneg_left (Y.upper t) (exp_pos _).le).trans_eq ?_
    rw [mul_left_comm, ← exp_add, sub_add_cancel, neg_mul]
  · intro g
    have hu' := mul_nonneg (mul_nonneg hp.le (poly_nonneg k (T.coord g)))
      (exp_pos (growth (c / 2) b ν μ (T.coord g))).le
    refine (h g).trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul (hu _) (hw _) (hv _) hu') (mul_nonneg hA (exp_pos _).le)).trans_eq ?_)
    simp only [poly, pow_add]
    rw [show -(c / 2) * (μ + η + M) * mass (T.coord g) - 2 * rho (c / 2) b ν (T.coord g) =
      -(c / 2) * M * mass (T.coord g) + (growth (c / 2) b ν μ (T.coord g) +
        growth (c / 2) b ν η (T.coord g)) by unfold growth; ring, exp_add, exp_add]
    ring

/-- The Ξ-weighted integral needed in the proof of Theorem 6.15.
Choose N₀ = ν⁺ and leave a factor of dimension N - N₀ on the first side. -/
theorem positivity_test (T : Cartan dg J) (Y : Density (c / 2) b ν J)
    (H : HC (c / 2) b ν Ξ) (hc : 0 < c) (hU : IsBounded c μ Ξ U)
    {N₀ : ℝ} (hover : N₀ - N < μ) (f : G → ℂ) (hf : AEStronglyMeasurable f dg)
    {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ g, ‖f g‖ ≤ A * exp (-(c / 2) * (N - N₀) * mass (T.coord g)) *
      (U (T.coord g) * Ξ (T.coord g))) : Integrable f dg :=
  haar_two T Y H hc hU (xi_bounded hc.le H) (fun t ↦ (H.pos t).le)
    (M := N - N₀) (by linarith) f hf hA h

/-- The almost square integrability test in Lemma 6.13. With N = 0
the case ν = 0 is treated by compactness or amenability in the paper. -/
theorem almost_square (T : Cartan dg J) (Y : Density (c / 2) b ν J)
    (hc : 0 < c) (hb : 0 ≤ b) (hN : ν ≤ N) (h₀ : 0 < N ∨ ν < N)
    (p : ℝ) (hp : 2 < p) (f : G → ℂ) (hf : Measurable f) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ g, ‖f g‖ ≤ A * exp (-(c / 2) * N * mass (T.coord g))) (hN₀ : 0 ≤ N) :
    Integrable (fun g ↦ ‖f g‖ ^ p) dg := by
  have hd : 0 < N * p - 2 * ν := by
    rcases h₀ with h₀ | h₀ <;> nlinarith
  apply T.decay Y.nonneg _ (by fun_prop) (mul_pos (half_pos hc) hd)
    (Real.rpow_nonneg hA p) 0 (fun t ↦ -(c / 2) * N * mass t * p)
    (by unfold mass; fun_prop) _ Y.C
  · intro t
    refine (mul_le_mul_of_nonneg_left (Y.upper t) (exp_pos _).le).trans ?_
    rw [mul_left_comm, ← exp_add]
    apply mul_le_mul_of_nonneg_left _ Y.pos.le
    apply exp_le_exp.mpr
    unfold rho
    linarith [mul_nonneg hb (moment_nonneg t)]
  · intro g
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), poly, pow_zero, mul_one,
      exp_mul, ← Real.mul_rpow hA (exp_pos _).le]
    exact Real.rpow_le_rpow (norm_nonneg _) (h g) (by linarith)

/-- On a compact source the one-variable estimate gives the original
growth exponent without any condition on the first margin. -/
theorem compact_lift [IsFiniteMeasure dg] (H : HC (c / 2) b ν Ξ) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (N' : ℝ) (f : Coord n → G → ℂ) (hf : ∀ t, AEStronglyMeasurable (f t) dg)
    {A : ℝ} (hA : 0 ≤ A) (h : ∀ t g, ‖f t g‖ ≤ A * exp (-(c / 2) * N' * mass t)) :
    (∀ t, Integrable (f t) dg) ∧ IsBounded c (N' - ν) Ξ (fun t ↦ ∫ g, ‖f t g‖ ∂dg) := by
  have hi (t) : Integrable (f t) dg :=
    (integrable_const _).mono' (hf t) (Eventually.of_forall (h t))
  refine ⟨hi, (isBounded_iff hc H).mpr ⟨dg.real Set.univ * A + 1, 0,
    by have : 0 ≤ dg.real Set.univ := measureReal_nonneg; positivity, fun t ↦ ?_⟩⟩
  refine (integral_mono (hi t).norm (integrable_const _) (h t)).trans ?_
  rw [integral_const, smul_eq_mul, ← mul_assoc, poly, pow_zero, mul_one]
  apply mul_le_mul (by linarith) _ (exp_pos _).le
    (add_nonneg (mul_nonneg measureReal_nonneg hA) zero_le_one)
  apply exp_le_exp.mpr
  unfold growth rho
  linarith [mul_nonneg hb (moment_nonneg t)]

end BMSZ.Analysis
