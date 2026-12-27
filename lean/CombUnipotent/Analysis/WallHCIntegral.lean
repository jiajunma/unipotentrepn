import CombUnipotent.Analysis.WallHCWeight
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Three logarithmic integrals for the wall estimate -/

noncomputable section
namespace BMSZ.Analysis.WallHC
open Real Set MeasureTheory

abbrev Variables := ℝ × ℝ × ℝ

def box : Set Variables := Icc 0 2 ×ˢ Icc 0 1 ×ˢ Icc 0 1

theorem box_compact : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

/-- Density apart from the normalizing constant. The three variables
are 1 + Re z, squared directional coordinate, and imaginary radius. -/
def density (d : ℕ) (x : Variables) : ℝ :=
  max (2*x.1 - x.1^2 - x.2.2^2) 0 * (x.2.1*(1-x.2.1)) * x.2.2^(d-1)

def test (d : ℕ) (t : ℝ) (x : Variables) := majorant d t x.1 x.2.1 x.2.2

theorem test_cont (d : ℕ) (t : ℝ) : ContinuousOn (test d t) box := by
  have ha := shift_pos t
  unfold test majorant
  have hc : Continuous fun x : Variables ↦ ((x.1+shift t)*(x.2.1+shift t))^2 * (x.2.2+shift t)^d :=
    by fun_prop
  refine continuousOn_const.div hc.continuousOn ?_
  rintro ⟨s,b,r⟩ ⟨⟨hs,_⟩,⟨hb,_⟩,hr,_⟩
  change ((s+shift t)*(b+shift t))^2 * (r+shift t)^d ≠ 0
  positivity

def kernel (t x : ℝ) := (x + shift t)⁻¹

theorem density_test {d : ℕ} (hd : 0 < d) (t : ℝ) (x : Variables) (h : x ∈ box) :
    density d x * test d t x ≤ 2 * growthFactor d t *
      (kernel t x.1 * (kernel t x.2.1 * kernel t x.2.2)) := by
  rcases x with ⟨s,b,r⟩
  rcases h with ⟨⟨hs,_⟩,⟨hb,hb'⟩,hr,_⟩
  have ha := shift_pos t
  have h₁ : max (2*s-s^2-r^2) 0 ≤ 2*(s+shift t) := by
    apply max_le <;> nlinarith [sq_nonneg s,sq_nonneg r]
  have h₂ : b*(1-b) ≤ b+shift t := by nlinarith
  have h₃ : r^(d-1) ≤ (r+shift t)^(d-1) :=
    pow_le_pow_left₀ hr (by linarith) _
  have he : density d (s,b,r) ≤ 2*(s+shift t)*(b+shift t)*(r+shift t)^(d-1) :=
    mul_le_mul (mul_le_mul h₁ h₂ (mul_nonneg hb (sub_nonneg.mpr hb')) (by positivity))
      h₃ (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_right he (majorant_pos d t hs hb hr).le).trans_eq ?_
  simp only [majorant, kernel]
  rw [show (r+shift t)^d = (r+shift t)^(d-1)*(r+shift t) by
    rw [← pow_succ, Nat.sub_add_cancel hd]]
  field_simp

theorem kernel_cont (t : ℝ) {u : ℝ} : ContinuousOn (kernel t) (Icc 0 u) :=
  (continuousOn_id.add continuousOn_const).inv₀ fun _ hx ↦
    (add_pos_of_nonneg_of_pos hx.1 (shift_pos t)).ne'

theorem kernel_integral {u t : ℝ} (hu : 0 ≤ u) (h₂ : u ≤ 2) (ht : 0 ≤ t) :
    (∫ x in Icc 0 u, kernel t x) ≤ 4*(1+t) := by
  have ha := shift_pos t
  have hd (x : ℝ) (hx : x ∈ uIcc 0 u) :
      HasDerivAt (fun y ↦ log (y+shift t)) (kernel t x) x := by
    rw [uIcc_of_le hu] at hx
    have h := (add_pos_of_nonneg_of_pos hx.1 ha).ne'
    simpa only [kernel,one_div] using ((hasDerivAt_id' x).add_const (shift t)).log h
  have hc : IntervalIntegrable (kernel t) volume 0 u := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hu]
    exact kernel_cont t
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hu,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc,zero_add]
  have hlog : log (shift t) = -4*t := log_exp _
  linarith [log_le_sub_one_of_pos (add_pos_of_nonneg_of_pos hu ha),shift_le ht]

theorem integral_test {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in box, density d x * test d t x) ≤
      2 * growthFactor d t * (4*(1+t))^3 := by
  let f : Variables → ℝ := fun x ↦ kernel t x.1 * (kernel t x.2.1 * kernel t x.2.2)
  have hc : ContinuousOn f box := by
    have hk : ContinuousOn (fun x : Variables ↦ kernel t x.1) box :=
      (kernel_cont (u := 2) t).comp continuous_fst.continuousOn (fun _ hx ↦ hx.1)
    have hk' : ContinuousOn (fun x : Variables ↦ kernel t x.2.1) box :=
      (kernel_cont (u := 1) t).comp (continuous_fst.comp continuous_snd).continuousOn
        (fun _ hx ↦ hx.2.1)
    have hk'' : ContinuousOn (fun x : Variables ↦ kernel t x.2.2) box :=
      (kernel_cont (u := 1) t).comp (continuous_snd.comp continuous_snd).continuousOn
        (fun _ hx ↦ hx.2.2)
    exact hk.mul (hk'.mul hk'')
  have h₁ : ContinuousOn (fun x ↦ density d x * test d t x) box :=
    (show Continuous (density d) by unfold density; fun_prop).continuousOn.mul (test_cont d t)
  have h₂ : ContinuousOn (fun x ↦ 2 * growthFactor d t * f x) box := continuousOn_const.mul hc
  refine (setIntegral_mono_on (h₁.integrableOn_compact box_compact)
    (h₂.integrableOn_compact box_compact) box_compact.measurableSet (density_test hd t)).trans ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by have := growthFactor_pos d t; positivity)
  change (∫ x in Icc (0:ℝ) 2 ×ˢ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1,
    kernel t x.1 * (kernel t x.2.1 * kernel t x.2.2)
    ∂(volume.prod (volume.prod volume))) ≤ _
  rw [← Measure.prod_restrict,← Measure.prod_restrict, integral_prod_mul (kernel t)
    (fun x : ℝ × ℝ ↦ kernel t x.1 * kernel t x.2), integral_prod_mul]
  have h₀ (u) : 0 ≤ ∫ x in Icc 0 u, kernel t x := by
    apply setIntegral_nonneg measurableSet_Icc
    exact fun x hx ↦ inv_nonneg.mpr (add_nonneg hx.1 (shift_pos t).le)
  have h := kernel_integral (u := 1) zero_le_one (by norm_num) ht
  rw [show (4*(1+t))^3 = 4*(1+t)*(4*(1+t)*(4*(1+t))) by ring]
  exact mul_le_mul (kernel_integral (by norm_num) le_rfl ht)
    (mul_le_mul h h (h₀ 1) (by positivity)) (mul_nonneg (h₀ 1) (h₀ 1)) (by positivity)

end BMSZ.Analysis.WallHC
