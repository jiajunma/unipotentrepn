import CombUnipotent.Analysis.NativeRallisDilationSector

/-! # A polynomial weight separating the base point from a closed exceptional set -/

noncomputable section
namespace BMSZ.Analysis.StarExact.Dilation
open Filter Topology MeasureTheory
open scoped Classical


def taper (D E x : ℝ) := (D-x)/(D-E)
def tent (E x : ℝ) := max 0 (1-x/E)

variable {D E x a b : ℝ}

theorem taper_nonneg (h : E < D) (hx : x ≤ D) : 0 ≤ taper D E x :=
  div_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr h.le)

theorem taper_lt (he : 0 < E) (hd : 2*E < D) : taper D E (2*E) < 1 :=
  (div_lt_one (by linarith : 0 < D-E)).mpr (by linarith)

theorem taper_le (he : 0 < E) (hd : 2*E < D) (h₀ : 0 ≤ x) (hx : x ≤ D)
    (ha : 0 ≤ a) (hb : 0 ≤ b) {z : ℝ} (hz : -b ≤ z) (hp : x < 2*E → a ≤ z) (j : ℕ) :
    a * tent E x - b * taper D E (2*E) ^ j ≤ z * taper D E x ^ j := by
  have h : E < D := by linarith
  have ht := taper_nonneg h hx
  have hr := taper_nonneg h hd.le
  have h₁ : 0 ≤ b * taper D E (2*E) ^ j := by positivity
  have h₂ : E ≤ x → tent E x = 0 := by
    intro h₂
    exact max_eq_left (sub_nonpos.mpr ((one_le_div he).mpr h₂))
  rcases lt_or_ge x (2*E) with hl|hl
  · have h₃ := hp hl
    apply le_trans (sub_le_self _ h₁)
    rcases le_total E x with hl|hl
    · rw [h₂ hl,mul_zero]
      exact mul_nonneg (ha.trans h₃) (pow_nonneg ht _)
    have h₄ : 1 ≤ taper D E x := (one_le_div (sub_pos.mpr h)).mpr (by linarith)
    have h₅ : tent E x ≤ 1 := max_le zero_le_one
      (sub_le_self _ (div_nonneg h₀ he.le))
    exact mul_le_mul h₃ (h₅.trans (one_le_pow₀ h₄)) (le_max_left _ _) (ha.trans h₃)
  rw [h₂ (by linarith),mul_zero,zero_sub]
  have h₃ : taper D E x ≤ taper D E (2*E) :=
    div_le_div_of_nonneg_right (sub_le_sub_left hl _) (sub_nonneg.mpr h.le)
  exact (neg_le_neg (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht h₃ j) hb)).trans
    (by rw [← neg_mul]; exact mul_le_mul_of_nonneg_right hz (pow_nonneg ht j))

end BMSZ.Analysis.StarExact.Dilation
