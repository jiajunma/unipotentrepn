import CombUnipotent.Analysis.WallHCGeometry

/-! # Bounding the normalized modular weight by a separable flag majorant -/

noncomputable section
namespace BMSZ.Analysis.WallHC
open Real

def shift (t : ℝ) : ℝ := exp (-4*t)

theorem shift_pos (t : ℝ) : 0 < shift t := exp_pos _
theorem shift_le {t : ℝ} (ht : 0 ≤ t) : shift t ≤ 1 := exp_le_one_iff.mpr (by linarith)

def growthFactor (d : ℕ) (t : ℝ) : ℝ := 36 * 4^d * exp (-(4+d)*t)

def majorant (d : ℕ) (t s b r : ℝ) : ℝ :=
  growthFactor d t / (((s+shift t)*(b+shift t))^2 * (r+shift t)^d)

theorem growthFactor_pos (d : ℕ) (t : ℝ) : 0 < growthFactor d t := by
  unfold growthFactor
  positivity

theorem majorant_pos (d : ℕ) (t : ℝ) {s b r : ℝ} (hs : 0 ≤ s) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    0 < majorant d t s b r := by
  have := shift_pos t
  exact div_pos (growthFactor_pos d t) (by positivity)

namespace Flag
variable (F : Flag)

theorem shifted_length {t : ℝ} (ht : 0 ≤ t) :
    exp (2*t) * ((F.s+shift t)*(F.b+shift t)) ≤ 6 * F.lengthSq t := by
  have h := F.length_lower ht
  have hq : exp (2*t) * shift t = exp (-2*t) := by
    rw [shift, ← exp_add]; congr 1; ring
  calc
    _ = 2 * (exp (2*t) * (F.s * F.b/2)) +
        (exp (2*t) * shift t) * (F.s + F.b + shift t) := by ring
    _ ≤ 2 * F.lengthSq t + exp (-2*t) * 4 := by
      rw [hq]
      exact add_le_add (by linarith [h.2]) (mul_le_mul_of_nonneg_left
        (by linarith [F.s₂,F.b₁,shift_le ht]) (exp_pos _).le)
    _ ≤ _ := by linarith [h.1]

theorem shifted_volume {t : ℝ} (ht : 0 ≤ t) {v : ℝ} (hv : 0 < v) (he : v^2 = F.volumeSq t) :
    exp t * (F.r+shift t) ≤ 4*v := by
  obtain ⟨h₁,h₂⟩ := F.volume_lower ht hv he
  have h₃ : exp t * shift t ≤ exp (-t) := by
    rw [shift,← exp_add,exp_le_exp]; linarith
  have h₄ : exp (-t) * F.r ≤ exp (-t) := mul_le_of_le_one_right (exp_pos _).le F.r₁
  rw [sinh_eq] at h₂
  nlinarith

/-- The diagonal lengths in the ordered Iwasawa frame. The first
column and the area determine the two diagonal entries. -/
structure Diagonal (F : Flag) (t : ℝ) where
  x : ℝ
  y : ℝ
  x_pos : 0 < x
  y_pos : 0 < y
  first : x^2 = F.lengthSq t
  area : (x*y)^2 = F.volumeSq t

variable {F} {t : ℝ}

theorem Diagonal.upper (D : F.Diagonal t) (ht : 0 ≤ t) (d : ℕ) {w : ℝ} (hw : 0 < w)
    (hm : (D.x ^ (2*(4+d)) * D.y ^ (2*d)) * w^2 = 1) :
    w ≤ majorant d t F.s F.b F.r := by
  have hx := D.x_pos
  have hy := D.y_pos
  have h₁ := F.shifted_length ht
  rw [← D.first] at h₁
  have h₂ := F.shifted_volume ht (mul_pos hx hy) D.area
  have h₃ : (D.x^2)^2 * (D.x*D.y)^d * w = 1 := by
    apply (sq_eq_sq₀ (by positivity) zero_le_one).mp
    rw [one_pow,mul_pow,mul_pow,← pow_mul,← pow_mul, ← pow_mul, mul_pow,
      ← mul_assoc,← pow_add]
    simpa only [show 2*(2*2)+2*d = 2*(4+d) by ring, Nat.mul_comm d 2] using hm
  have hs := F.s₀
  have hb := F.b₀
  have hr := F.r₀
  have hv := shift_pos t
  have h := mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ 2)
    (pow_le_pow_left₀ (by positivity) h₂ d) (by positivity) (by positivity)
  have h' := mul_le_mul_of_nonneg_right h hw.le
  have hex : exp (-(4+d)*t) * (exp (2*t)^2 * exp t ^ d) = 1 := by
    rw [← exp_natCast_mul,← exp_natCast_mul,← exp_add,← exp_add]
    push_cast
    rw [show -(4+(d:ℝ))*t+(2*(2*t)+d*t) = 0 by ring,exp_zero]
  apply (le_div_iff₀ (by positivity :
    0 < ((F.s+shift t)*(F.b+shift t))^2 * (F.r+shift t)^d)).mpr
  unfold growthFactor
  calc
    _ = exp (-(4+d)*t) * ((exp (2*t)*((F.s+shift t)*(F.b+shift t)))^2 *
        (exp t*(F.r+shift t))^d * w) := by
      conv_lhs => rw [← one_mul (w * _), ← hex]
      rw [mul_pow (exp (2*t)),mul_pow (exp t)]
      ring
    _ ≤ exp (-(4+d)*t) * ((6*D.x^2)^2 * (4*(D.x*D.y))^d * w) :=
      mul_le_mul_of_nonneg_left h' (exp_pos _).le
    _ = _ := by
      rw [mul_pow 4]
      linear_combination (36*4^d*exp (-(4+d)*t)) * h₃

end Flag
end BMSZ.Analysis.WallHC
