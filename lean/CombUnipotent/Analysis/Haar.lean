import CombUnipotent.Analysis.Cartan

/-!
# Haar integrals

The only group integration input here is the Cartan formula on nonnegative
radial functions. Matrix coefficients need not be radial. The conclusion of
`haar_double` concerns the original product measure, including compact factors.
-/

noncomputable section
namespace BMSZ.Analysis
open Real MeasureTheory Filter

variable {n m : ℕ} {b c ν ν' μ N N' N'' D δ : ℝ}
  {Ξ : Coord n → ℝ} {Ξ' J' F : Coord m → ℝ} {J : Coord n → ℝ}
  {G G' : Type*} [MeasurableSpace G] [MeasurableSpace G'] {dg : Measure G} {dg' : Measure G'}

/-- The group-dependent input. The Haar normalization and chamber indicator
are part of J. This formula is needed only for nonnegative radial functions. -/
structure Cartan (dg : Measure G) (J : Coord n → ℝ) where
  coord : G → Coord n
  meas : Measurable J
  formula : ∀ (f : Coord n → ℝ), Measurable f → (∀ t, 0 ≤ f t) →
    (∫⁻ g, ENNReal.ofReal (f (coord g)) ∂dg) = ∫⁻ t, ENNReal.ofReal (f t * J t)

theorem Cartan.integrate (T : Cartan dg J) {E : Type*} [NormedAddCommGroup E]
    (f : G → E) (hf : AEStronglyMeasurable f dg)
    (U : Coord n → ℝ) (hU : Measurable U) (hu : ∀ t, 0 ≤ U t)
    (h : ∀ g, ‖f g‖ ≤ U (T.coord g)) (hi : Integrable (fun t ↦ U t * J t))
    (hj : ∀ t, 0 ≤ J t) :
    Integrable f dg ∧ (∫ g, ‖f g‖ ∂dg) ≤ ∫ t, U t * J t := by
  have hm : (∫⁻ g, ENNReal.ofReal ‖f g‖ ∂dg) ≤ ∫⁻ t, ENNReal.ofReal (U t * J t) :=
    (lintegral_mono (μ := dg) (f := fun g ↦ ENNReal.ofReal ‖f g‖)
      (g := fun g ↦ ENNReal.ofReal (U (T.coord g))) fun g ↦
        ENNReal.ofReal_le_ofReal (h g)).trans_eq (T.formula U hU hu)
  have hfi : Integrable f dg :=
    ⟨hf, (hasFiniteIntegral_iff_norm f).mpr (hm.trans_lt hi.lintegral_lt_top)⟩
  have hp (t : Coord n) := mul_nonneg (hu t) (hj t)
  refine ⟨hfi, (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hp)).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hfi.norm (Eventually.of_forall fun _ ↦ norm_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hp)]
  exact hm

@[fun_prop] theorem continuous_joint_right (a b N N' : ℝ) (t : Coord n) :
    Continuous fun r : Coord m ↦ joint a b N N' t r := by
  unfold joint mixed mass
  fun_prop

/-- Proposition 6.12, absolute estimate on the original group. -/
theorem haar_lift (X : Input c b ν' μ Ξ' J' F) (H : HC (c / 2) b ν Ξ)
    (T' : Cartan dg' J') (hmeas : Measurable F)
    (hb : 0 ≤ b) (hδ : b = c / 2 * δ)
    (hD : D = μ + N - ν') (hd : 0 < D) (N' : ℝ) :
    ∃ U : Coord n → ℝ, (∀ t, 0 < U t) ∧ IsBounded c (N' - ν - loss δ D) Ξ U ∧
      ∀ (A : ℝ) (_ : 0 ≤ A) (t : Coord n) (f : G' → ℂ),
        AEStronglyMeasurable f dg' →
        (∀ g, ‖f g‖ ≤ A * exp (joint (c / 2) b N N' t (T'.coord g)) * F (T'.coord g)) →
        Integrable f dg' ∧ (∫ g, ‖f g‖ ∂dg') ≤ A * U t ∧ ‖∫ g, f g ∂dg'‖ ≤ A * U t := by
  obtain ⟨U, hU, hUb, hcart⟩ := cartan_lift X H hb hδ hD hd N'
  refine ⟨U, hU, hUb, ?_⟩
  intro A hA t f hf h
  let V (r : Coord m) := A * exp (joint (c / 2) b N N' t r) * F r
  have hv (r : Coord m) : 0 ≤ V r :=
    mul_nonneg (mul_nonneg hA (exp_pos _).le) (X.nonneg r)
  have hm : Measurable V :=
    (measurable_const.mul (continuous_joint_right _ _ _ _ t).rexp.measurable).mul hmeas
  have hnorm : (fun r ↦ ‖((V r * J' r : ℝ) : ℂ)‖) = fun r ↦ V r * J' r := by
    funext r
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (hv r) (X.jac.nonneg r))]
  have hh := hcart A hA t (fun r ↦ ((V r * J' r : ℝ) : ℂ))
    (Complex.continuous_ofReal.measurable.comp (hm.mul T'.meas)).aestronglyMeasurable
    (fun r ↦ by rw [congrFun hnorm r]; exact le_of_eq (mul_assoc _ _ _))
  have hi := hh.1.norm
  have he := hh.2.1
  rw [hnorm] at hi he
  obtain ⟨hfi, hb'⟩ := T'.integrate f hf V hm hv h hi X.jac.nonneg
  exact ⟨hfi, hb'.trans he, (norm_integral_le_integral_norm _).trans (hb'.trans he)⟩

/-- One-sided integrability criterion. The exponent is after inserting the
Jacobian. This also covers the Ξ test for positivity. -/
theorem Cartan.decay (T : Cartan dg J) (hj : ∀ t, 0 ≤ J t) {E : Type*}
    [NormedAddCommGroup E] (f : G → E) (hf : AEStronglyMeasurable f dg)
    {d A : ℝ} (hd : 0 < d) (hA : 0 ≤ A) (k : ℕ) (u : Coord n → ℝ)
    (hu : Continuous u) (h : ∀ g, ‖f g‖ ≤ A * poly k (T.coord g) * exp (u (T.coord g)))
    (C : ℝ) (hjac : ∀ t, exp (u t) * J t ≤ C * exp (-d * mass t)) :
    Integrable f dg := by
  let V (t : Coord n) := A * poly k t * exp (u t)
  have hv (t : Coord n) : 0 ≤ V t :=
    mul_nonneg (mul_nonneg hA (poly_nonneg _ _)) (exp_pos _).le
  have hm : Continuous V := by unfold V poly mass; fun_prop
  refine (T.integrate f hf V hm.measurable hv h ?_ hj).1
  refine ((poly_exp_integrable k hd n).const_mul (A * C)).mono'
    (hm.measurable.mul T.meas).aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (mul_nonneg (hv t) (hj t))]
  unfold V
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hjac t)
    (mul_nonneg hA (poly_nonneg k t))).trans_eq (by ring)

/-- If a coefficient is η-bounded, insertion of a one-group oscillator
coefficient of dimension M is integrable for η + M > ν. -/
theorem haar_one {η M : ℝ} {U : Coord n → ℝ} (T : Cartan dg J)
    (Y : Density (c / 2) b ν J) (H : HC (c / 2) b ν Ξ)
    (hc : 0 < c) (hb : 0 ≤ b) (hU : IsBounded c η Ξ U) (he : ν < η + M)
    {E : Type*} [NormedAddCommGroup E] (f : G → E) (hf : AEStronglyMeasurable f dg)
    {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ g, ‖f g‖ ≤ A * exp (-(c / 2) * M * mass (T.coord g)) * U (T.coord g)) :
    Integrable f dg := by
  obtain ⟨C, k, hp, hu⟩ := (isBounded_iff hc.le H).mp hU
  have hd := mul_pos (half_pos hc) (sub_pos.mpr he)
  apply T.decay Y.nonneg f hf hd (mul_nonneg hA hp.le) k
    (fun t ↦ growth (c / 2) b ν η t - c / 2 * M * mass t)
    (by unfold growth rho mass moment; fun_prop) _ Y.C
  · intro t
    refine (mul_le_mul_of_nonneg_left (Y.upper t) (exp_pos _).le).trans ?_
    rw [mul_left_comm, ← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (second_exponent t hb)) Y.pos.le
  · intro g
    exact (h g).trans ((mul_le_mul_of_nonneg_left (hu _)
      (mul_nonneg hA (exp_pos _).le)).trans_eq (by
        rw [sub_eq_add_neg, exp_add]; simp only [neg_mul]; ring))

/-- Absolute convergence and Fubini for (7.8), including the compact directions.
Only the two separate Cartan formulas are used. -/
theorem haar_double [SFinite dg] [SFinite dg']
    (X : Input c b ν' μ Ξ' J' F) (Y : Density (c / 2) b ν J)
    (H : HC (c / 2) b ν Ξ) (T : Cartan dg J) (T' : Cartan dg' J') (hmeas : Measurable F)
    (hb : 0 ≤ b) (hδ : b = c / 2 * δ)
    (hD : D = μ + N - ν') (hd : 0 < D) (he : loss δ D < N' + N'' - 2 * ν)
    (A : ℝ) (hA : 0 ≤ A) (f : G → G' → ℂ)
    (hf : StronglyMeasurable (Function.uncurry f))
    (h : ∀ g g', ‖f g g'‖ ≤ A * exp (-(c / 2) * N'' * mass (T.coord g)) *
      exp (joint (c / 2) b N N' (T.coord g) (T'.coord g')) * F (T'.coord g')) :
    Integrable (Function.uncurry f) (dg.prod dg') ∧
      (∫ g, ∫ g', f g g' ∂dg' ∂dg) = ∫ g', ∫ g, f g g' ∂dg ∂dg' := by
  obtain ⟨U, _, hu, hI⟩ := haar_lift X H T' hmeas hb hδ hD hd N'
  have inner (g : G) := hI _ (mul_nonneg hA (exp_pos _).le) (T.coord g) (f g)
    (hf.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable (h g)
  have hi : Integrable (Function.uncurry f) (dg.prod dg') := by
    rw [integrable_prod_iff hf.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun g ↦ (inner g).1,
      haar_one (M := N'') T Y H X.hc hb hu (by linarith)
        _ hf.norm.integral_prod_right'.aestronglyMeasurable hA ?_⟩
    intro g
    change ‖∫ g', ‖f g g'‖ ∂dg'‖ ≤ _
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact (inner g).2.1
  exact ⟨hi, integral_integral_swap hi⟩

end BMSZ.Analysis
