import CombUnipotent.Analysis.PrincipalSeries

/-!
# Lower bound on a wall of the positive chamber of Sp(2,2)

A single interval of length one in the Cartan coordinate of the source
suffices. The target point lies on a wall, where only a pointwise bound
is being tested.
-/

noncomputable section
namespace BMSZ.Analysis.Principal
open MeasureTheory Real Filter Set
open QuaternionicBoundary (line line_preserving line_measurable radialMeasure kernel_pos)

def wall (t : ℝ) : Coord 2 := ![t,0]

theorem wall_mass (t : ℝ) : mass (wall t) = |t| := by
  simp [mass,wall,Fin.sum_univ_two]

theorem wall_moment (t : ℝ) : moment (wall t) = 0 := by
  simp [moment,wall,Fin.sum_univ_two]

theorem jacobian (B r : ℝ) (hr : 0 ≤ r) :
    line (source.jacobian B) r = B * (sinh r ^ 4 * sinh (2*r)) := by
  have hm : (fun _ ↦ r) ∈ source.chamber := by
    refine ⟨fun i j h ↦ ?_,fun _ ↦ .inl hr⟩
    exact (not_lt_of_ge (le_of_eq (Subsingleton.elim (α := Fin 1) j i)) h).elim
  change source.jacobian B (fun _ ↦ r) = _
  rw [RootDensity.Signature.jacobian,Set.indicator_of_mem hm]
  change B * (∏ i : Fin 1, ((∏ j ∈ Finset.Ioi i, (sinh (r+r)^4 * sinh (r-r)^4)) *
    sinh r ^ 4 * sinh (2*r)^1)) = _
  simp

private theorem sinh_lower {r : ℝ} (hr : 1 ≤ r) : exp r / 4 ≤ sinh r := by
  rw [sinh_eq]
  linarith [add_one_le_exp r,exp_le_one_iff.mpr (by linarith : -r ≤ 0)]

theorem jacobian_lower {B r : ℝ} (hB : 0 < B) (hr : 1 ≤ r) :
    B/4^5 * exp (6*r) ≤ line (source.jacobian B) r := by
  rw [jacobian B r (by linarith)]
  have h := pow_le_pow_left₀ (by positivity) (sinh_lower hr) 4
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul h (sinh_lower (by linarith : 1 ≤ 2*r)) (by positivity)
      (by positivity)) hB.le)
  rw [div_pow,← exp_natCast_mul,show 6*r = (4 : ℕ)*r + 2*r by norm_num; ring, exp_add]
  ring

theorem wall_vacuum (t : ℝ) (r : Coord 1) :
    Vacuum.coefficient 2 0 2 (wall t) r =
      RankOne.kernel t (r 0)^4 * RankOne.kernel t 0^2 * RankOne.kernel 0 (r 0)^4 := by
  simp [Vacuum.coefficient,Vacuum.row,wall,Fin.prod_univ_two,Vacuum.overlap_zero]
  simp only [RankOne.kernel,sub_zero,add_zero]
  ring

theorem vacuum_lower {t : ℝ} {r : Coord 1} (ht : 0 ≤ t) (hr : t ≤ r 0) :
    exp (-10*r 0) ≤ Vacuum.coefficient 2 0 2 (wall t) r := by
  rw [wall_vacuum]
  have h₁ := (RankOne.kernel_bounds t (r 0)).1
  have h₂ := (RankOne.kernel_bounds t 0).1
  have h₃ := (RankOne.kernel_bounds 0 (r 0)).1
  rw [abs_of_nonneg ht,abs_of_nonneg (ht.trans hr),max_eq_right hr] at h₁
  rw [abs_of_nonneg ht,abs_zero,max_eq_left ht] at h₂
  rw [abs_zero,abs_of_nonneg (ht.trans hr),max_eq_right (ht.trans hr)] at h₃
  have h₂' := (exp_le_exp.mpr (neg_le_neg hr)).trans h₂
  have h₄ := mul_le_mul (pow_le_pow_left₀ (exp_pos _).le h₁ 4)
    (pow_le_pow_left₀ (exp_pos _).le h₂' 2) (by positivity) (pow_pos (kernel_pos _ _) _).le
  refine le_trans (le_of_eq ?_) (mul_le_mul h₄ (pow_le_pow_left₀ (exp_pos _).le h₃ 4)
    (by positivity) (le_trans (by positivity) h₄))
  simp only [← exp_natCast_mul,← exp_add]
  congr 1
  norm_num
  ring

variable {K : Type*} [MeasurableSpace K] {dk : Measure K} [IsProbabilityMeasure dk]
  (P : Projection dk)

theorem integrand_lower {t : ℝ} {r : Coord 1} (ht : 0 ≤ t) (hr : t ≤ r 0) :
    exp (-11*r 0) ≤ P.phi r * Vacuum.coefficient 2 0 2 (wall t) r := by
  have h := P.lower r
  rw [abs_of_nonneg (ht.trans hr)] at h
  refine le_trans (le_of_eq ?_) (mul_le_mul h (vacuum_lower ht hr)
    (exp_pos _).le ((exp_pos _).le.trans h))
  rw [← exp_add]
  ring_nf

variable {H : Type*} [MeasurableSpace H] {dh : Measure H} {B : ℝ}
  (S : Cartan (n := 1) dh (source.jacobian B))

/-- Haar integration of the positive coefficient dominates the contribution from
the interval [t,t+1]. Only measurability of the Cartan coordinate is needed. -/
theorem wall_lower (hB : 0 < B) (hS : Measurable S.coord) {t : ℝ} (ht : 1 ≤ t)
    (F : H → ℝ) (hi : Integrable F dh)
    (hf : ∀ y, F y = P.phi (S.coord y) * Vacuum.coefficient 2 0 2 (wall t) (S.coord y)) :
    B/4^5 * exp (-11) * exp (-5*t) ≤ ∫ y, F y ∂dh := by
  let J : Coord 1 → ℝ := source.jacobian B
  let I := Icc t (t+1)
  let U : ℝ → ℝ := I.indicator (fun _ ↦ exp (-11*(t+1)))
  have hu : Measurable U := measurable_const.indicator measurableSet_Icc
  have hu' (y : H) : U (S.coord y 0) ≤ F y := by
    rw [hf]
    by_cases h : S.coord y 0 ∈ I
    · rw [show U (S.coord y 0) = _ from indicator_of_mem h _]
      exact (exp_le_exp.mpr (mul_le_mul_of_nonpos_left h.2 (by norm_num : (-11:ℝ) ≤ 0))).trans
        (integrand_lower P (zero_le_one.trans ht) h.1)
    · unfold U
      rw [indicator_of_notMem h]
      exact mul_nonneg ((exp_pos _).le.trans (P.lower _)) (Vacuum.coefficient_pos ..).le
  have hp (y : H) : 0 ≤ F y :=
    le_trans (indicator_nonneg (fun _ _ ↦ (exp_pos _).le) _) (hu' y)
  let d := B/4^5 * exp (-11) * exp (-5*t)
  have hlow (r : ℝ) : I.indicator (fun _ ↦ ENNReal.ofReal d) r ≤
      ENNReal.ofReal (line J r) * ENNReal.ofReal (U r) := by
    by_cases h : r ∈ I
    · rw [indicator_of_mem h]
      unfold U
      rw [indicator_of_mem h]
      have hj := jacobian_lower hB (ht.trans h.1)
      rw [← ENNReal.ofReal_mul (le_trans (by positivity) hj)]
      apply ENNReal.ofReal_le_ofReal
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_trans
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left h.1 (by norm_num : (0:ℝ) ≤ 6))) (by positivity)) hj)
          (exp_pos _).le)
      unfold d
      rw [mul_assoc,mul_assoc,← exp_add,← exp_add]
      ring_nf
    · rw [indicator_of_notMem h]
      exact bot_le
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hp)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hp)]
  refine le_trans ?_ (lintegral_mono (μ := dh)
    (f := fun y ↦ ENNReal.ofReal (U (S.coord y 0))) (fun y ↦ ENNReal.ofReal_le_ofReal (hu' y)))
  rw [(line_preserving S hS).lintegral_comp hu.ennreal_ofReal]
  unfold radialMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ (line_measurable S.meas).ennreal_ofReal
      hu.ennreal_ofReal]
  refine le_trans (le_of_eq ?_) (lintegral_mono hlow)
  rw [lintegral_indicator (show MeasurableSet I from measurableSet_Icc),setLIntegral_const]
  simp [I,Real.volume_Icc,d]


/-- The exponential lower bound along the wall is incompatible with any polynomial
allowance once the exponent is increased. -/
theorem wall_growth {Ξ : Coord 2 → ℝ} (hc : HC (2/2) 4 7 Ξ)
    {η : ℝ} (he : -2 < η) {V : Coord 2 → ℝ} (hv : IsBounded 2 η Ξ V)
    {d b : ℝ} (hd : 0 < d) (hb : 0 ≤ b) :
    ¬ ∀ t : ℝ, 1 ≤ t → d * exp (-5*t) ≤ b * V (wall t) := by
  intro h
  obtain ⟨C,k,hC,hk⟩ := (isBounded_iff (by norm_num) hc).mp hv
  have hlim := tendsto_exp_mul_div_rpow_atTop (k : ℝ) (η+2) (by linarith)
  obtain ⟨x,hx,hx'⟩ := ((eventually_gt_atTop (2 : ℝ)).and
    (hlim.eventually (eventually_gt_atTop (b*C*exp (η+2)/d)))).exists
  change b*C*exp (η+2)/d < exp ((η+2)*x) / x ^ (k : ℝ) at hx'
  rw [rpow_natCast,div_lt_div_iff₀ hd (by positivity)] at hx'
  let t := x - 1
  have ht : 1 ≤ t := by unfold t; linarith
  have hV := (h t ht).trans (mul_le_mul_of_nonneg_left (hk (wall t)) hb)
  simp only [growth,poly,rho,wall_mass,wall_moment,abs_of_nonneg (zero_le_one.trans ht)] at hV
  have hx₀ : 1+t = x := by unfold t; ring
  rw [hx₀,show -(2/2) * η * t - (2/2 * 7 * t - 4*0) = -(η+7)*t by ring] at hV
  apply hx'.not_ge
  have hmain := mul_le_mul_of_nonneg_left hV (exp_pos ((η+7)*t + (η+2))).le
  rw [mul_left_comm _ d,← exp_add, show (η+7)*t + (η+2) + -5*t = (η+2)*x by
    rw [← hx₀]; ring, mul_left_comm _ b, mul_left_comm _ (C*x^k),← exp_add,
    show (η+7)*t + (η+2) + -(η+7)*t = η+2 by ring] at hmain
  linarith only [hmain]

end BMSZ.Analysis.Principal
