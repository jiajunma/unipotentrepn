import CombUnipotent.Analysis.SphericalLowerHC
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# An elementary estimate on a rank-one root group

For multiplicities m,n of the indivisible and doubled roots use the
two blocks of Lebesgue coordinates with anisotropic weights 1 and 2.
Boxes of logarithmic radius r have volume C exp((m + 2n) r).
-/

noncomputable section
namespace BMSZ.Analysis.Positive.Shell
open Real MeasureTheory Finset

abbrev Space (m n : ℕ) := Coord m × Coord n

variable {m n : ℕ}

def size (z : Space m n) :=
  (1 + ∑ i, z.1 i ^ 2)^2 + ∑ j, z.2 j ^ 2

def height (z : Space m n) := log (size z) / 4

theorem one_le_size (z : Space m n) : 1 ≤ size z := by
  unfold size
  have hx : 0 ≤ ∑ i, z.1 i ^ 2 := by positivity
  have hy : 0 ≤ ∑ j, z.2 j ^ 2 := by positivity
  nlinarith

theorem height_nonneg (z : Space m n) : 0 ≤ height z :=
  div_nonneg (log_nonneg (one_le_size z)) (by norm_num)

theorem height_cont : Continuous (height (m := m) (n := n)) := by
  have h : Continuous (size (m := m) (n := n)) := by unfold size; fun_prop
  exact (h.log fun z ↦ (zero_lt_one.trans_le (one_le_size z)).ne').div_const 4

theorem two_height (z : Space m n) : exp (2 * height z) ^ 2 = size z := by
  rw [sq, ← exp_add, height, show 2 * (log (size z) / 4) + 2 * (log (size z) / 4) =
    log (size z) by ring, exp_log (zero_lt_one.trans_le (one_le_size z))]

def cube (m : ℕ) (r : ℝ) : Set (Coord m) :=
  Set.Icc (fun _ ↦ -exp r) (fun _ ↦ exp r)

def box (m n : ℕ) (r : ℝ) : Set (Space m n) := cube m r ×ˢ cube n (2*r)

theorem in_cube {x : Coord m} {r : ℝ} (h : ∑ i, x i ^ 2 ≤ exp r ^ 2) :
    x ∈ cube m r := by
  have he (i : Fin m) : |x i| ≤ exp r := by
    apply (sq_le_sq₀ (abs_nonneg _) (exp_pos _).le).mp
    rw [sq_abs]
    exact (single_le_sum (f := fun i ↦ x i ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ i)).trans h
  exact ⟨fun i ↦ (abs_le.mp (he i)).1, fun i ↦ (abs_le.mp (he i)).2⟩

theorem in_box (z : Space m n) {r : ℝ} (hr : height z ≤ r) : z ∈ box m n r := by
  have h : size z ≤ exp (2*r)^2 := by
    rw [← two_height]
    exact pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.mpr (by linarith)) _
  unfold size at h
  have hx : 0 ≤ ∑ i, z.1 i ^ 2 := by positivity
  have hy : 0 ≤ ∑ j, z.2 j ^ 2 := by positivity
  refine ⟨in_cube ?_, in_cube (by nlinarith)⟩
  rw [sq, ← exp_add, ← two_mul]
  exact (sq_le_sq₀ hx (exp_pos _).le).mp (by nlinarith)

theorem cube_volume (m : ℕ) (r : ℝ) :
    volume.real (cube m r) = 2 ^ m * exp (m * r) := by
  have h : (fun _ : Fin m ↦ -exp r) ≤ fun _ ↦ exp r := fun _ ↦ neg_le_self (exp_pos _).le
  rw [cube, Measure.real, Real.volume_Icc_pi_toReal h]
  simp only [sub_neg_eq_add, ← two_mul, prod_const, card_univ, Fintype.card_fin, mul_pow,
    exp_natCast_mul]

def dim (m n : ℕ) : ℝ := m + 2 * (n : ℝ)

theorem box_volume (m n : ℕ) (r : ℝ) :
    volume.real (box m n r) = 2^(m+n) * exp (dim m n * r) := by
  change ((volume.prod volume) (cube m r ×ˢ cube n (2*r))).toReal = _
  rw [Measure.prod_prod, ENNReal.toReal_mul]
  change volume.real (cube m r) * volume.real (cube n (2*r)) = _
  rw [cube_volume, cube_volume, pow_add, mul_mul_mul_comm, ← exp_add]
  unfold dim
  ring_nf

open scoped ENNReal

def kernel (δ : ℝ) (z : Space m n) := exp (-(dim m n + δ) * height z)
def layer (m n : ℕ) (δ : ℝ) (i : ℕ) : Space m n → ℝ≥0∞ :=
  (box m n (i+1)).indicator fun _ ↦ ENNReal.ofReal (exp (-(dim m n + δ) * i))

theorem box_compact (m n : ℕ) (r : ℝ) : IsCompact (box m n r) :=
  isCompact_Icc.prod isCompact_Icc

theorem layer_meas (m n : ℕ) (δ : ℝ) (i : ℕ) : Measurable (layer m n δ i) :=
  measurable_const.indicator (box_compact m n _).measurableSet

theorem kernel_le {δ : ℝ} (hδ : 0 < δ) (z : Space m n) :
    ENNReal.ofReal (kernel δ z) ≤ ∑' i, layer m n δ i z := by
  let i := ⌊height z⌋₊
  refine le_trans ?_ (le_tsum (fun j ↦ layer m n δ j z) i)
  have hi : height z ≤ i + 1 := (Nat.lt_floor_add_one _).le
  rw [layer, Set.indicator_of_mem (in_box z hi)]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (mul_le_mul_of_nonpos_left
    (Nat.floor_le (height_nonneg z)) (by apply neg_nonpos.mpr; unfold dim; positivity)))

def scale (m n : ℕ) := 2^(m+n) * exp (dim m n)

theorem layer_integral (m n : ℕ) (δ : ℝ) (i : ℕ) :
    (∫⁻ z, layer m n δ i z) = ENNReal.ofReal (scale m n * exp (-δ)^i) := by
  rw [layer, lintegral_indicator (box_compact m n _).measurableSet, setLIntegral_const,
    ← ofReal_measureReal ((box_compact m n _).measure_lt_top.ne),
    ← ENNReal.ofReal_mul (exp_pos _).le, box_volume, ← exp_natCast_mul]
  congr 1
  unfold scale
  rw [mul_left_comm, ← exp_add, mul_assoc, ← exp_add]
  ring_nf

theorem kernel_integral (m n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (∫⁻ z : Space m n, ENNReal.ofReal (kernel δ z)) ≤
      ENNReal.ofReal (scale m n * (1 - exp (-δ))⁻¹) := by
  have h₀ := (exp_pos (-δ)).le
  have h₁ : exp (-δ) < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos hδ)
  have hs := (summable_geometric_of_lt_one h₀ h₁).mul_left (scale m n)
  refine (lintegral_mono (kernel_le hδ)).trans_eq ?_
  rw [lintegral_tsum (fun i ↦ (layer_meas m n δ i).aemeasurable)]
  simp_rw [layer_integral]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ by unfold scale; positivity) hs,
    tsum_mul_left, tsum_geometric_of_lt_one h₀ h₁]

theorem geometric {δ : ℝ} (hδ : 0 < δ) : (1 - exp (-δ))⁻¹ ≤ (1+δ) / δ := by
  have h₁ : 0 < 1 - exp (-δ) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hδ))
  rw [← one_div, div_le_div_iff₀ h₁ hδ]
  have h : (1+δ) * exp (-δ) ≤ 1 := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos δ)]
    linarith [Real.add_one_le_exp δ]
  linarith

theorem estimate (m n : ℕ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (h₁ : ε ≤ 1) :
    (∫⁻ z : Space m n, ENNReal.ofReal (kernel (c*ε) z)) ≤
      ENNReal.ofReal (scale m n * ((1+c)/c) / ε) := by
  refine (kernel_integral m n (mul_pos hc hε)).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_div_assoc, show (1+c)/c/ε = (1+c)/(c*ε) by field_simp]
  exact mul_le_mul_of_nonneg_left ((geometric (mul_pos hc hε)).trans
    (div_le_div_of_nonneg_right (by nlinarith) (mul_pos hc hε).le)) (by unfold scale; positivity)

end BMSZ.Analysis.Positive.Shell
