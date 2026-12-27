import CombUnipotent.Analysis.RootDensity
import CombUnipotent.Analysis.DoubleThresholdGaussian
import CombUnipotent.Analysis.Consequences

/-!
# The quaternionic equality case for Proposition 7.4

The middle group is of type C* and the two outside groups of type D*.
Each complex grading has dimensions (2,2). This file treats the exact radial
integrand, including the two Jacobians with arbitrary positive normalizations.
-/

noncomputable section
namespace BMSZ.Analysis.QuaternionicBoundary
open MeasureTheory Real RootDensity
open DoubleThreshold (quadrant)

def middle : Signature := ⟨.Cstar,2,2,by simp [Valid]⟩
def outside : Signature := ⟨.Dstar,2,2,by simp [Valid]⟩

/-- The printed inequalities hold, but the sum of the two margins is exactly δ. -/
theorem parameters :
    let N := (middle.dim : ℝ)
    let N' := (outside.dim : ℝ)
    let ν := middle.kind.nu N
    let ν' := outside.kind.nu N'
    let μ := -ν'
    let D := μ + N - ν'
    let E := N' + N' - 2*ν
    outside.kind = middle.kind.dual ∧ 2*ν < N'+N' ∧ ν'-N < μ ∧
      D = 2 ∧ E = 2 ∧ D+E = middle.kind.delta := by
  norm_num [middle,outside,Signature.dim,Kind.dual,Kind.nu,Kind.delta,Kind.mult]

/-- A direct bound on the trivial coefficient in the D* source. -/
theorem trivial_input {Ξ : Coord 1 → ℝ} (h : HC (2/2) 4 1 Ξ) :
    IsBounded 2 (-1) Ξ (fun _ ↦ 1) :=
  trivial_bounded (by norm_num) (by norm_num) h

def line (J : Coord 1 → ℝ) (r : ℝ) := J (fun _ ↦ r)

theorem line_measurable {J : Coord 1 → ℝ} (h : Measurable J) : Measurable (line J) :=
  h.comp (show Measurable (fun r : ℝ ↦ fun _ : Fin 1 ↦ r) by fun_prop)

theorem middle_jacobian (C t : ℝ) (ht : 0 ≤ t) :
    line (middle.jacobian C) t = C * sinh (2*t)^3 := by
  have hm : (fun _ ↦ t) ∈ middle.chamber := by
    refine ⟨fun i j h ↦ ?_,fun _ ↦ .inl ht⟩
    exact (not_lt_of_ge (le_of_eq (Subsingleton.elim (α := Fin 1) j i)) h).elim
  change middle.jacobian C (fun _ ↦ t) = _
  rw [Signature.jacobian,Set.indicator_of_mem hm]
  change C * (∏ i : Fin 1, ((∏ j ∈ Finset.Ioi i, (sinh (t+t)^4 * sinh (t-t)^4)) *
    sinh t ^ 0 * sinh (2*t)^3)) = _
  simp

theorem outside_jacobian (B r : ℝ) (hr : 0 ≤ r) :
    line (outside.jacobian B) r = B * sinh (2*r) := by
  have hm : (fun _ ↦ r) ∈ outside.chamber := by
    refine ⟨fun i j h ↦ ?_,fun _ ↦ .inl hr⟩
    exact (not_lt_of_ge (le_of_eq (Subsingleton.elim (α := Fin 1) j i)) h).elim
  change outside.jacobian B (fun _ ↦ r) = _
  rw [Signature.jacobian,Set.indicator_of_mem hm]
  change B * (∏ i : Fin 1, ((∏ j ∈ Finset.Ioi i, (sinh (r+r)^4 * sinh (r-r)^4)) *
    sinh r ^ 0 * sinh (2*r)^1)) = _
  simp

def profile (x : ℝ × ℝ) := RankOne.kernel x.1 x.2 ^ 4 * RankOne.kernel x.1 0 ^ 4

theorem kernel_continuous : Continuous (fun x : ℝ × ℝ ↦ RankOne.kernel x.1 x.2) := by
  unfold RankOne.kernel
  simp_rw [RankOne.overlap_eq]
  fun_prop (disch := intros; exact (cosh_pos _).ne')

theorem kernel_pos (t r : ℝ) : 0 < RankOne.kernel t r :=
  (exp_pos _).trans_le (RankOne.kernel_bounds _ _).1

theorem profile_continuous : Continuous profile :=
  (kernel_continuous.pow 4).mul
    ((kernel_continuous.comp (continuous_fst.prodMk continuous_const)).pow 4)

theorem profile_pos (x : ℝ × ℝ) : 0 < profile x :=
  mul_pos (pow_pos (kernel_pos _ _) _) (pow_pos (kernel_pos _ _) _)

def radial (C B : ℝ) (x : ℝ × ℝ) :=
  line (middle.jacobian C) x.1 * line (outside.jacobian B) x.2 * profile x

variable {C B : ℝ} {x : ℝ × ℝ}

theorem radial_measurable (C B : ℝ) : Measurable (radial C B) :=
  (((line_measurable (middle.measurable C)).comp measurable_fst).mul
    ((line_measurable (outside.measurable B)).comp measurable_snd)).mul
      profile_continuous.measurable

theorem radial_nonneg (hC : 0 < C) (hB : 0 < B) (x : ℝ × ℝ) : 0 ≤ radial C B x :=
  mul_nonneg (mul_nonneg ((middle.density hC).nonneg _) ((outside.density hB).nonneg _))
    (profile_pos _).le

theorem threshold_eq (x : ℝ × ℝ) :
    DoubleThreshold.kernel 1 2 2 4 x = exp (-2*|x.1-x.2|) := by
  rw [DoubleThreshold.kernel]
  congr 1
  rcases le_total x.1 x.2 with h | h
  · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
    ring

private theorem sinh_lower {t : ℝ} (h : 1 ≤ t) : exp (2*t) / 4 ≤ sinh (2*t) := by
  rw [sinh_eq]
  linarith [add_one_le_exp (2*t),exp_le_one_iff.mpr (by linarith : -(2*t) ≤ 0)]

theorem radial_lower (hC : 0 < C) (hB : 0 < B) (hx : x ∈ quadrant 1) :
    C*B/4^4 * DoubleThreshold.kernel 1 2 2 4 x ≤ radial C B x := by
  obtain ⟨ht,hr⟩ := show 1 ≤ x.1 ∧ 1 ≤ x.2 from hx
  have ht' := zero_le_one.trans ht
  have hr' := zero_le_one.trans hr
  have hk := (RankOne.kernel_bounds x.1 x.2).1
  have hl := (RankOne.kernel_bounds x.1 0).1
  rw [abs_of_nonneg ht',abs_of_nonneg hr'] at hk
  rw [abs_of_nonneg ht',abs_zero,max_eq_left ht'] at hl
  have hp := mul_le_mul (pow_le_pow_left₀ (exp_pos _).le hk 4)
    (pow_le_pow_left₀ (exp_pos _).le hl 4) (by positivity) (pow_pos (kernel_pos _ _) _).le
  have hu := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (sinh_lower ht) 3) hC.le
  have hv := mul_le_mul_of_nonneg_left (sinh_lower hr) hB.le
  have hj := mul_le_mul hu hv (by positivity) (le_trans (by positivity) hu)
  rw [radial,middle_jacobian C _ ht',outside_jacobian B _ hr']
  refine le_trans (le_of_eq ?_) (mul_le_mul hj hp (by positivity) (le_trans (by positivity) hj))
  rw [DoubleThreshold.kernel,div_pow]
  simp only [← exp_natCast_mul]
  rw [show -1 * 2 * x.2 - 1 * 2 * x.1 + 1 * 4 * min x.1 x.2 =
    (3 : ℕ) * (2*x.1) + 2*x.2 + ((4 : ℕ) * -max x.1 x.2 + (4 : ℕ) * -x.1) by
      norm_num
      linear_combination 4 * min_add_max x.1 x.2]
  rw [exp_add,exp_add,exp_add]
  ring

theorem radial_diverges (hC : 0 < C) (hB : 0 < B) :
    ¬ IntegrableOn (radial C B) (quadrant 0) := by
  intro hi
  have h := DoubleThreshold.necessary (a := 1) (R := 1) zero_lt_one zero_le_one hi
    (by positivity : 0 < C*B/4^4)
    (fun x hx ↦ (radial_lower hC hB hx).trans (Real.le_norm_self _))
  norm_num at h

end BMSZ.Analysis.QuaternionicBoundary
