import CombUnipotent.Analysis.Growth

/-!
# The rank-one obstruction to the original estimates

The positive diagonal factors of a normalized Gaussian give cosh weights.
All assertions here concern the explicit integrals in the model. The group
interpretation uses Sp(2,ℝ) and O(1,1), with compatible compact characters.
-/

noncomputable section
namespace BMSZ.Analysis.RankOne
open Real MeasureTheory Filter Set

/-- Overlap of the unit Gaussian with its normalized dilation. -/
def overlap (w : ℝ) :=
  exp (-w / 2) / √π * ∫ x : ℝ, exp (-(exp (-w) * x) ^ 2 / 2) * exp (-x ^ 2 / 2)

theorem overlap_eq (w : ℝ) : overlap w = exp (-log (cosh w) / 2) := by
  have h (x : ℝ) : exp (-(exp (-w) * x) ^ 2 / 2) * exp (-x ^ 2 / 2) =
      exp (-(exp (-w) * cosh w) * x ^ 2) := by
    rw [← exp_add, cosh_eq]
    have h₁ : exp (-w) * exp w = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    congr 1
    linear_combination x ^ 2 / 2 * h₁
  have hpos := cosh_pos w
  simp_rw [overlap, h, integral_gaussian]
  apply (sq_eq_sq₀ (by positivity) (exp_pos _).le).mp
  rw [mul_pow, div_pow, sq_sqrt pi_pos.le, sq_sqrt (by positivity), ← exp_natCast_mul,
    ← exp_natCast_mul]
  norm_num
  rw [show 2 * (-w / 2) = -w by ring, show 2 * (-log (cosh w) / 2) =
    -log (cosh w) by ring, exp_neg (log _), exp_log hpos]
  field_simp

def kernel (t r : ℝ) := overlap (t + r) * overlap (t - r)

theorem kernel_eq (t r : ℝ) : kernel t r = (√(cosh (t + r) * cosh (t - r)))⁻¹ := by
  rw [kernel, overlap_eq, overlap_eq, ← exp_add,
    show -log (cosh (t + r)) / 2 + -log (cosh (t - r)) / 2 =
      -((log (cosh (t + r)) + log (cosh (t - r))) / 2) by ring,
    ← log_mul (cosh_pos _).ne' (cosh_pos _).ne', exp_neg, exp_half,
    exp_log (mul_pos (cosh_pos _) (cosh_pos _))]

theorem kernel_bounds (t r : ℝ) :
    exp (-max |t| |r|) ≤ kernel t r ∧ kernel t r ≤ 2 * exp (-max |t| |r|) := by
  have h : |t + r| + |t - r| = 2 * max |t| |r| := by
    rw [paired_weights, ← min_add_max |t| |r|]
    ring
  obtain ⟨a,b⟩ := log_cosh_bounds (t + r)
  obtain ⟨c,d⟩ := log_cosh_bounds (t - r)
  rw [kernel, overlap_eq, overlap_eq, ← exp_add]
  constructor
  · exact exp_le_exp.mpr (by linarith)
  · rw [← exp_log (by norm_num : (0 : ℝ) < 2), ← exp_add, exp_log (by norm_num : (0 : ℝ) < 2)]
    exact exp_le_exp.mpr (by linarith)

/-- The old right hand side, up to a fixed constant, on the diagonal in
Lemma 6.8 and on the target alone in the proof of Proposition 6.12. -/
def oldPower (k : ℕ) (t : ℝ) := (cosh (t / 2) ^ k)⁻¹

theorem oldPower_le (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    oldPower k t ≤ 2 ^ k * exp (-(k : ℝ) * t / 2) := by
  have h := (log_cosh_bounds (t / 2)).1
  rw [abs_of_nonneg (by positivity : 0 ≤ t / 2)] at h
  rw [oldPower, ← exp_log (cosh_pos _), ← exp_natCast_mul,
    ← exp_log (by norm_num : (0 : ℝ) < 2), ← exp_natCast_mul, ← exp_neg, ← exp_add, exp_log (by norm_num : (0 : ℝ) < 2)]
  apply exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) k)]

theorem no_product (C : ℝ) (hc : 0 ≤ C) :
    ∃ t : ℝ, 0 ≤ t ∧ C * oldPower 4 t < kernel t t := by
  let t := 16 * C
  have ht : 0 ≤ t := by unfold t; positivity
  refine ⟨t, ht, (mul_le_mul_of_nonneg_left (oldPower_le 4 ht) hc).trans_lt
    (lt_of_lt_of_le ?_ (kernel_bounds t t).1)⟩
  rw [max_self, abs_of_nonneg ht, ← mul_assoc]
  norm_num
  rw [← lt_div_iff₀ (exp_pos _), ← exp_sub]
  ring_nf
  have h := add_one_le_exp t
  unfold t at *
  linarith

/-- In the reverse direction the compact-spherical input has coefficient
cosh(λr). Setting λ = 0 gives the trivial representation. -/
def integrand (lam t r : ℝ) := cosh (lam * r) * kernel t r
def lift (lam t : ℝ) := ∫ r, integrand lam t r

theorem integrand_pos (lam t r : ℝ) : 0 < integrand lam t r :=
  mul_pos (cosh_pos _) ((exp_pos _).trans_le (kernel_bounds t r).1)

theorem integrand_integrable {lam : ℝ} (hl : 0 ≤ lam) (hu : lam < 1) (t : ℝ) :
    Integrable (integrand lam t) := by
  refine ((atom_integrable 0 (sub_pos.mpr hu)).const_mul 2).mono' ?_ ?_
  · unfold integrand kernel
    simp_rw [overlap_eq]
    exact Continuous.aestronglyMeasurable
      (by fun_prop (disch := intros; exact (cosh_pos _).ne'))
  filter_upwards with r
  have hx := (log_le_iff_le_exp (cosh_pos (lam * r))).mp (log_cosh_bounds _).2
  have hy : exp (-max |t| |r|) ≤ exp (-|r|) := exp_le_exp.mpr (neg_le_neg (le_max_right _ _))
  rw [Real.norm_of_nonneg (integrand_pos lam t r).le]
  refine (mul_le_mul hx ((kernel_bounds t r).2.trans
    (mul_le_mul_of_nonneg_left hy (by norm_num))) ((exp_pos _).le.trans
      (kernel_bounds t r).1) (exp_pos _).le).trans_eq ?_
  rw [abs_mul, abs_of_nonneg hl, mul_left_comm, ← exp_add]
  simp only [atom, pow_zero, one_mul]
  congr 2
  ring

private theorem lower_interval {lam t a b y : ℝ} (hl : 0 ≤ lam) (hu : lam < 1)
    (hab : a ≤ b) (h : ∀ r ∈ Icc a b, y ≤ integrand lam t r) :
    (b - a) * y ≤ lift lam t := by
  have hi := integrand_integrable hl hu t
  have hm := setIntegral_mono_on
    (integrableOn_const (C := y) measure_Icc_lt_top.ne) hi.integrableOn measurableSet_Icc h
  rw [setIntegral_const, volume_real_Icc_of_le hab, smul_eq_mul] at hm
  exact hm.trans (setIntegral_le_integral hi (Eventually.of_forall fun r ↦
    (integrand_pos _ _ r).le))

theorem trivial_lower {t : ℝ} (ht : 0 ≤ t) : t * exp (-t) ≤ lift 0 t := by
  have h := lower_interval (t := t) (y := exp (-t)) le_rfl zero_lt_one
    ht (by
      intro r hr
      rw [integrand, zero_mul, cosh_zero, one_mul]
      simpa only [abs_of_nonneg hr.1, abs_of_nonneg ht,
        max_eq_left hr.2] using (kernel_bounds t r).1)
  simpa using h

/-- At D = δ there is no loss in Definition 6.5, but the pure power fails. -/
theorem no_pure_power (C : ℝ) (hc : 0 ≤ C) :
    ∃ t : ℝ, 0 ≤ t ∧ C * oldPower 2 t < lift 0 t := by
  let t := 4 * C + 1
  have ht : 0 ≤ t := by unfold t; positivity
  refine ⟨t, ht, (mul_le_mul_of_nonneg_left (oldPower_le 2 ht) hc).trans_lt
    (lt_of_lt_of_le ?_ (trivial_lower ht))⟩
  rw [← mul_assoc]
  norm_num
  rw [show -(2 * t) / 2 = -t by ring]
  exact mul_lt_mul_of_pos_right (by unfold t; linarith) (exp_pos _)

theorem twisted_lower {lam t : ℝ} (hl : 0 ≤ lam) (hu : lam < 1) (ht : 0 ≤ t) :
    exp (lam * t) / 2 * exp (-(t + 1)) ≤ lift lam t := by
  have h := lower_interval (t := t) (y := exp (lam * t) / 2 * exp (-(t + 1)))
    hl hu (show t ≤ t + 1 by linarith) (by
      intro r hr
      have h₁ : exp (lam * t) / 2 ≤ cosh (lam * r) := by
        rw [cosh_eq]
        have hm := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.1 hl)
        linarith [exp_pos (-(lam * r))]
      have h₂ : exp (-(t + 1)) ≤ kernel t r := by
        refine le_trans (exp_le_exp.mpr (neg_le_neg ?_)) (kernel_bounds t r).1
        rw [abs_of_nonneg ht, abs_of_nonneg (ht.trans hr.1), max_eq_right hr.1]
        exact hr.2
      exact mul_le_mul h₁ h₂ (exp_pos _).le (cosh_pos _).le)
  simpa using h

/-- With 0 < λ < 1 the old exponent itself fails for the explicit model
coefficient, even with an arbitrary polynomial multiplier. -/
theorem no_old_exponent {lam : ℝ} (hl : 0 < lam) (hu : lam < 1) (C : ℝ) (k : ℕ) :
    ∃ t : ℝ, 0 ≤ t ∧ C * (1 + t) ^ k * exp (-t) < lift lam t := by
  have hlim := tendsto_exp_mul_div_rpow_atTop (k : ℝ) lam hl
  obtain ⟨x, hx, hx'⟩ := ((eventually_gt_atTop (1 : ℝ)).and
    (hlim.eventually (eventually_gt_atTop (2 * C * exp (1 + lam))))).exists
  change 2 * C * exp (1 + lam) < exp (lam * x) / x ^ (k : ℝ) at hx'
  rw [rpow_natCast, lt_div_iff₀ (by positivity)] at hx'
  have h := mul_lt_mul_of_pos_right hx' (exp_pos (-(x + lam)))
  have ht := sub_nonneg.mpr hx.le
  refine ⟨x - 1, ht, lt_of_lt_of_le ?_ (twisted_lower hl.le hu ht)⟩
  rw [show 1 + (x - 1) = x by ring, show -(x - 1) = (1 + lam) + -(x + lam) by ring,
    exp_add, div_mul_eq_mul_div, ← exp_add (lam * (x - 1)),
    show lam * (x - 1) + - (x - 1 + 1) = lam * x + -(x + lam) by ring,
    exp_add (lam * x)]
  linarith only [h]

/-- The loss predicted by the corrected estimate is attained in this example. -/
theorem lift_upper {lam t : ℝ} (hl : 0 ≤ lam) (hu : lam < 1) (ht : 0 ≤ t) :
    lift lam t ≤ (4 + 4 * ∫ x, atom 0 (1 - lam) x) * (1 + t) * exp (-(1 - lam) * t) := by
  let d := 1 - lam
  have hd : 0 < d := sub_pos.mpr hu
  have h (r : ℝ) : integrand lam t r ≤ 2 * exp (-d * t) * envelope 0 d t r := by
    have hx := (log_le_iff_le_exp (cosh_pos (lam * r))).mp (log_cosh_bounds _).2
    refine (mul_le_mul hx (kernel_bounds t r).2
      ((exp_pos _).le.trans (kernel_bounds t r).1) (exp_pos _).le).trans ?_
    have henv := envelope_bound 0 d ht r
    simp only [pow_zero, one_mul] at henv
    apply le_trans _ (mul_le_mul_of_nonneg_left henv (by positivity))
    rw [abs_mul, abs_of_nonneg hl, abs_of_nonneg ht, mul_left_comm, ← exp_add,
      mul_assoc, ← exp_add]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply exp_le_exp.mpr
    unfold d
    rcases le_total |r| t with h | h
    · rw [max_eq_left h, max_eq_right (sub_nonpos.mpr h)]
      nlinarith
    · rw [max_eq_right h, max_eq_left (sub_nonneg.mpr h)]
      linarith
  refine (integral_mono (integrand_integrable hl hu t)
    ((envelope_integrable 0 hd t).const_mul _) h).trans ?_
  rw [integral_const_mul, integral_envelope 0 hd ht, mul_comm (2 * _), mul_assoc]
  have hi := integral_nonneg (μ := volume) (atom_nonneg 0 (1 - lam))
  unfold d
  nlinarith [mul_nonneg (mul_nonneg hi ht) (exp_pos (-(1 - lam) * t)).le,
    exp_pos (-(1 - lam) * t)]

theorem mass_one (t : Coord 1) : mass t = |t 0| := by simp [mass]
theorem moment_one (t : Coord 1) : moment t = 0 := by simp [moment]

/-- With N=N'=2, ν'=0 and ν=2 the source passes the convergence test.
The output integral has the corrected bound and fails the original one. -/
theorem rank_one_growth {lam : ℝ} (hl : 0 < lam) (hu : lam < 1)
    {Ξ' Ξ : Coord 1 → ℝ} (H' : HC (1 / 2) 1 0 Ξ') (H : HC (1 / 2) 1 2 Ξ) :
    let μ := -2 * lam
    let D := μ + 2 - 0
    let f := fun t : Coord 1 ↦ lift lam |t 0|
    0 < D ∧ IsBounded 1 μ Ξ' (fun r ↦ cosh (lam * r 0)) ∧
    IsBounded 1 (2 - 2 - loss 2 D) Ξ f ∧ ¬ IsBounded 1 (2 - 2) Ξ f := by
  dsimp only
  refine ⟨by linarith, (isBounded_iff zero_le_one H').mpr ?_,
    (isBounded_iff zero_le_one H).mpr ?_, fun h ↦ ?_⟩
  · refine ⟨1, 0, one_pos, fun r ↦ ?_⟩
    have h := (log_le_iff_le_exp (cosh_pos (lam * r 0))).mp (log_cosh_bounds _).2
    rw [abs_mul, abs_of_pos hl] at h
    refine h.trans_eq ?_
    simp only [poly, pow_zero, one_mul, growth, rho, mass_one, moment_one]
    congr 1
    ring
  · have hi := integral_nonneg (μ := volume) (atom_nonneg 0 (1 - lam))
    refine ⟨4 + 4 * ∫ x, atom 0 (1 - lam) x, 1, by positivity,
      fun t ↦ (lift_upper hl.le hu (abs_nonneg (t 0))).trans_eq ?_⟩
    simp only [poly, mass_one, pow_one, growth, rho, loss, moment_one]
    rw [max_eq_left (by linarith : 0 ≤ 2 - (-2 * lam + 2 - 0))]
    congr 2
    ring
  · obtain ⟨C,k,_,hb⟩ := (isBounded_iff zero_le_one H).mp h
    obtain ⟨t, ht, hgt⟩ := no_old_exponent hl hu C k
    apply hgt.not_ge
    have hbound := hb (fun _ ↦ t)
    simp only [poly, growth, rho, mass_one, moment_one, abs_of_nonneg ht] at hbound
    refine hbound.trans_eq ?_
    congr 2
    ring

/-- The two opposite characters of the boost subgroup. The nonidentity
component of the quotient by the central involution exchanges them. -/
abbrev Pair := Bool → ℂ

def weight (lam r : ℝ) (i : Bool) := exp (if i then -(lam * r) else lam * r)

def action (lam r : ℝ) (e : Bool) : Pair →ₗ[ℂ] Pair where
  toFun v i := weight lam r i * v (i ^^ e)
  map_add' v w := funext fun i ↦ mul_add _ _ _
  map_smul' z v := by
    ext i
    change _ * (z * v (i ^^ e)) = z * (_ * v (i ^^ e))
    ring

theorem action_mul (lam r s : ℝ) (e f : Bool) (v : Pair) :
    action lam r e (action lam s f v) =
    action lam (r + if e then -s else s) (e ^^ f) v := by
  ext i
  change (weight lam r i : ℂ) * (weight lam s (i ^^ e) * v ((i ^^ e) ^^ f)) =
    (weight lam _ i : ℂ) * v (i ^^ (e ^^ f))
  rw [← mul_assoc, ← Complex.ofReal_mul]
  cases e <;> cases f <;> cases i <;> simp [weight, ← exp_add] <;> ring_nf <;> simp

theorem action_id (lam : ℝ) (v : Pair) : action lam 0 false v = v := by
  ext i
  change (weight lam 0 i : ℂ) * v (i ^^ false) = v i
  simp [weight]

def pairing (u v : Pair) : ℂ := (u false * v false + u true * v true) / 2

theorem spherical (lam r : ℝ) (e : Bool) :
    pairing (action lam r e 1) 1 = (cosh (lam * r) : ℂ) := by
  change ((weight lam r false : ℂ) * 1 * 1 + (weight lam r true : ℂ) * 1 * 1) / 2 = _
  simp [weight, cosh_eq]

theorem input_majorant {lam : ℝ} (hl : 0 ≤ lam) (r : ℝ) (e : Bool) (u v : Pair) :
    ‖pairing (action lam r e u) v‖ ≤ ‖u‖ * ‖v‖ * exp (lam * |r|) := by
  have h (i : Bool) :
      ‖action lam r e u i * v i‖ ≤ ‖u‖ * ‖v‖ * exp (lam * |r|) := by
    have hw : weight lam r i ≤ exp (lam * |r|) := by
      rw [weight, show lam * |r| = |lam * r| by rw [abs_mul, abs_of_nonneg hl]]
      apply exp_le_exp.mpr
      split
      · exact neg_le_abs _
      · exact le_abs_self _
    change ‖(weight lam r i : ℂ) * u (i ^^ e) * v i‖ ≤ _
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (show
      0 ≤ weight lam r i from (exp_pos _).le)]
    exact (mul_le_mul (mul_le_mul hw (norm_le_pi_norm u _) (norm_nonneg _) (exp_pos _).le)
      (norm_le_pi_norm v _) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  rw [pairing, norm_div, Complex.norm_ofNat]
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    ((norm_add_le _ _).trans ((add_le_add (h false) (h true)).trans_eq (by ring)))

theorem input_bounded {lam : ℝ} (hl : 0 ≤ lam) {Ξ' : Coord 1 → ℝ}
    (H' : HC (1 / 2) 1 0 Ξ') :
    ∃ U : Coord 1 → ℝ, IsBounded 1 (-2 * lam) Ξ' U ∧
      ∀ (r : Coord 1) (e : Bool) (u v : Pair),
        ‖pairing (action lam (r 0) e u) v‖ ≤ ‖u‖ * ‖v‖ * U r := by
  refine ⟨fun r ↦ exp (lam * |r 0|), (isBounded_iff zero_le_one H').mpr
    ⟨1, 0, one_pos, ?_⟩, fun r e u v ↦ input_majorant hl _ e u v⟩
  intro r
  simp only [poly, pow_zero, one_mul, growth, rho, mass_one, moment_one]
  apply le_of_eq
  congr 1
  ring

end BMSZ.Analysis.RankOne
