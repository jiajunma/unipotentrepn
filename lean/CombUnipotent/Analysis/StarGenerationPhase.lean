import CombUnipotent.Analysis.StarGenerationRapid

/-! # The scalar polar of a pointwise decay estimate -/

noncomputable section
namespace BMSZ.Analysis.StarExact.Decay.Weight
open MeasureTheory Filter Topology QuotientDual
open scoped ComplexConjugate

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G]
  {dg : Measure G} {w : G → ℝ} (W : Weight dg w)

/-- A continuous phase, regularized at zero. -/
def phase (j : ℕ) (z : ℂ) : ℂ := conj z / (max (1 / (j + 1 : ℝ)) ‖z‖ : ℝ)

theorem phase_pos (j : ℕ) (z : ℂ) : 0 < max (1 / (j + 1 : ℝ)) ‖z‖ :=
  lt_of_lt_of_le (by positivity) (le_max_left _ _)

theorem phase_cont (j : ℕ) : Continuous (phase j) := by
  unfold phase
  have hc : Continuous fun z : ℂ ↦ conj z := continuous_star
  have hm : Continuous fun z : ℂ ↦ max (1 / (j + 1 : ℝ)) ‖z‖ :=
    continuous_const.max continuous_norm
  exact hc.div (Complex.continuous_ofReal.comp hm)
    (fun z ↦ Complex.ofReal_ne_zero.mpr (phase_pos j z).ne')

theorem phase_le (j : ℕ) (z : ℂ) : ‖phase j z‖ ≤ 1 := by
  rw [phase,norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg (phase_pos j z).le]
  exact (div_le_one (phase_pos j z)).mpr (le_max_right _ _)

theorem phase_mul (j : ℕ) (z : ℂ) :
    phase j z * z = ((‖z‖ ^ 2 / max (1 / (j + 1 : ℝ)) ‖z‖ : ℝ) : ℂ) := by
  rw [phase,div_mul_eq_mul_div,mul_comm (conj z),Complex.mul_conj,
    Complex.normSq_eq_norm_sq,Complex.ofReal_div]

def cut (j : ℕ) (u : ℝ) : ℝ := min 1 (max 0 (j + 1 - u))

theorem cut_nonneg (j : ℕ) (u : ℝ) : 0 ≤ cut j u :=
  le_min zero_le_one (le_max_left _ _)

def test (n j : ℕ) (a : G → ℂ) (g : G) : ℂ :=
  ((W.size n g * cut j (w g) : ℝ) : ℂ) * phase j (a g)

theorem test_cont (n j : ℕ) {a : G → ℂ} (ha : Continuous a) : Continuous (W.test n j a) := by
  have h₁ := W.continuous_size n
  have h₂ := W.continuous
  exact (Complex.continuous_ofReal.comp (h₁.mul (show Continuous (fun g ↦ cut j (w g))
    from by unfold cut; fun_prop))).mul ((phase_cont _).comp ha)

theorem test_le (n j : ℕ) (a : G → ℂ) (g : G) : ‖W.test n j a g‖ ≤ W.size n g := by
  have hs := (W.size_pos n g).le
  have hc := mul_nonneg hs (cut_nonneg j (w g))
  rw [test,norm_mul,Complex.norm_real,Real.norm_of_nonneg hc]
  exact (mul_le_of_le_one_right hc (phase_le _ _)).trans
    (mul_le_of_le_one_right hs (min_le_left _ _))

variable [OpensMeasurableSpace G]

theorem test_rapid (n j : ℕ) {a : G → ℂ} (ha : Continuous a) :
    W.test n j a ∈ Rapid dg w := by
  refine ⟨W.test_cont n j ha,fun m ↦ ?_⟩
  apply (W.integral.const_mul ((j + 1 : ℝ) ^ m)).mono'
    ((W.test_cont n j ha).norm.mul (W.continuous.pow m)).aestronglyMeasurable
  refine ae_of_all _ fun g ↦ ?_
  have hg := W.pos g
  simp only [Pi.mul_apply,Pi.pow_apply,
    Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_pos hg m).le)]
  by_cases h : w g ≤ j+1
  · rw [mul_comm]
    have h₀ := W.size_bound (Nat.zero_le n) g
    rw [pow_zero,mul_one] at h₀
    exact mul_le_mul (pow_le_pow_left₀ hg.le h m) ((W.test_le _ _ _ _).trans h₀)
      (norm_nonneg _) (by positivity)
  have hz : cut j (w g) = 0 := by
    rw [cut,max_eq_left (sub_nonpos.mpr (le_of_not_ge h)),min_eq_right zero_le_one]
  simp only [test,hz,mul_zero,Complex.ofReal_zero,zero_mul,norm_zero]
  positivity

omit [OpensMeasurableSpace G] in
theorem test_nonneg (n j : ℕ) (a : G → ℂ) (g : G) :
    0 ≤ (W.test n j a g * a g).re := by
  rw [test,mul_assoc,phase_mul,← Complex.ofReal_mul,Complex.ofReal_re]
  exact mul_nonneg (mul_nonneg (W.size_pos n g).le (cut_nonneg _ _))
    (div_nonneg (sq_nonneg _) (phase_pos _ _).le)

omit [OpensMeasurableSpace G] in
theorem eventual (n : ℕ) (a : G → ℂ) (g : G) :
    ∀ᶠ j in atTop, (W.test n j a g * a g).re = W.size n g * ‖a g‖ := by
  by_cases hz : a g = 0
  · filter_upwards with j
    simp [hz]
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (w g)),
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds (norm_pos_iff.mpr hz))] with j hj he
  have h : cut j (w g) = 1 := by
    exact min_eq_left ((show 1 ≤ j + 1 - w g by linarith).trans (le_max_right _ _))
  rw [test,mul_assoc,phase_mul,← Complex.ofReal_mul,Complex.ofReal_re,h,
    max_eq_right (le_of_lt he),sq,mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hz),mul_one]

end BMSZ.Analysis.StarExact.Decay.Weight
