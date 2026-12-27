import CombUnipotent.Analysis.StarGenerationSeries

/-! # Summing scalar kernels of increasing decay -/

noncomputable section
namespace BMSZ.Analysis.StarExact.Decay
open MeasureTheory Filter Topology QuotientDual OpenCell.Frechet

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G]
  {dg : Measure G} {w : G → ℝ}

structure Weight (dg : Measure G) (w : G → ℝ) where
  continuous : Continuous w
  one_le : ∀ g, 1 ≤ w g
  power : ℕ
  integral : Integrable (fun g ↦ (w g ^ power)⁻¹) dg

namespace Weight

variable (W : Weight dg w)

include W in
theorem pos (g : G) : 0 < w g := one_pos.trans_le (W.one_le g)

def size (n : ℕ) (g : G) := (w g ^ (n + W.power))⁻¹

theorem size_pos (n : ℕ) (g : G) : 0 < W.size n g :=
  inv_pos.mpr (pow_pos (W.pos g) _)

theorem size_le (n : ℕ) (g : G) : W.size n g ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (W.one_le g))

theorem continuous_size (n : ℕ) : Continuous (W.size n) :=
  (W.continuous.pow _).inv₀ (fun g ↦ ne_of_gt (pow_pos (W.pos g) _))

theorem size_bound {m n : ℕ} (h : m ≤ n) (g : G) :
    W.size n g * w g ^ m ≤ (w g ^ W.power)⁻¹ := by
  have hg := W.pos g
  rw [size,pow_add,mul_inv, mul_right_comm]
  exact mul_le_of_le_one_left (by positivity)
    ((inv_mul_le_iff₀ (pow_pos hg n)).mpr (by
      rw [mul_one]
      exact pow_le_pow_right₀ (W.one_le g) h))

variable
  {b : ℕ → ℝ} {f : ℕ → G → ℂ}
  (hs : Summable b) (hf : ∀ n, f n ∈ Rapid dg w)
  (hb : ∀ n g, ‖f n g‖ ≤ b n * W.size n g)

include hb in
theorem norm_bound (n : ℕ) (g : G) : ‖f n g‖ ≤ b n := by
  have h := hb n g
  have h' := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h) (W.size_pos n g)
  exact h.trans (mul_le_of_le_one_right h' (W.size_le n g))

include hs hb in
theorem sum_norm (g : G) : Summable (fun n ↦ ‖f n g‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ W.norm_bound hb n g) hs

variable [OpensMeasurableSpace G]

include hs hf hb in
theorem weighted (m : ℕ) :
    Integrable (fun g ↦ (∑' n, ‖f n g‖) * w g ^ m) dg := by
  have ht (g : G) : Summable (fun n ↦ ‖f n g‖ * w g ^ m) := (W.sum_norm hs hb g).mul_right _
  let a (n : ℕ) (g : G) := ‖f n g‖ * w g ^ m
  suffices h : Integrable (fun g ↦ ∑' n, a n g) dg by
    simpa only [a,tsum_mul_right] using h
  have hi : Integrable (fun g ↦ ∑ n ∈ Finset.range m, a n g) dg :=
    integrable_finsetSum _ (fun n _ ↦ (hf n).2 m)
  let c := fun n ↦ b (n + m)
  have hc : Summable c := (summable_nat_add_iff m).mpr hs
  have htail : Integrable (fun g ↦ ∑' n, a (n+m) g) dg := by
    apply (W.integral.const_mul (∑' n, c n)).mono'
    · exact (Measurable.tsum fun n ↦ (((hf (n+m)).1.norm.mul
        (W.continuous.pow m)).measurable)).aestronglyMeasurable
    refine ae_of_all _ fun g ↦ ?_
    have hg := W.pos g
    rw [Real.norm_of_nonneg (tsum_nonneg (fun n ↦ mul_nonneg (norm_nonneg _) (pow_pos hg _).le)),
      ← tsum_mul_right]
    refine ((summable_nat_add_iff m).mpr (ht g)).tsum_le_tsum ?_ (hc.mul_right _)
    intro n
    have hn := hb (n+m) g
    have hc' := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hn) (W.size_pos (n+m) g)
    apply (mul_le_mul_of_nonneg_right hn (pow_pos hg m).le).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (W.size_bound (Nat.le_add_left _ _) g) hc'
  apply (hi.add htail).congr
  exact ae_of_all _ fun g ↦ (ht g).sum_add_tsum_nat_add m

include hs hf hb in
theorem rapid : (fun g ↦ ∑' n, f n g) ∈ Rapid dg w := by
  have hc := continuous_tsum (fun n ↦ (hf n).1) hs (W.norm_bound hb)
  refine ⟨hc,fun m ↦ ?_⟩
  apply (W.weighted hs hf hb m).mono' (hc.norm.mul (W.continuous.pow m)).aestronglyMeasurable
  refine ae_of_all _ fun g ↦ ?_
  have hg := (pow_pos (W.pos g) m).le
  simp only [Pi.mul_apply,Pi.pow_apply,Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hg)]
  exact mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm (W.sum_norm hs hb g)) hg

include hs hf hb in
theorem sum_coeff {a : G → ℂ} (ha : Continuous a) {C : ℝ} {m : ℕ}
    (hm : ∀ g, ‖a g‖ ≤ C * w g ^ m) :
    HasSum (fun n ↦ ∫ g, f n g * a g ∂dg) (∫ g, (∑' n, f n g) * a g ∂dg) := by
  apply hasSum_integral_of_dominated_convergence (F := fun n g ↦ f n g * a g)
    (fun n g ↦ ‖f n g‖ * ‖a g‖) (fun n ↦ ((hf n).1.mul ha).aestronglyMeasurable)
  · exact fun _ ↦ ae_of_all _ fun _ ↦ (norm_mul _ _).le
  · exact ae_of_all _ fun g ↦ (W.sum_norm hs hb g).mul_right _
  · simp only [tsum_mul_right]
    have hcf := continuous_tsum (fun n ↦ (hf n).1.norm) hs
      (fun n g ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact W.norm_bound hb n g)
    apply ((W.weighted hs hf hb m).const_mul C).mono' (hcf.mul ha.norm).aestronglyMeasurable
    refine ae_of_all _ fun g ↦ ?_
    have hv : 0 ≤ ∑' n, ‖f n g‖ := tsum_nonneg fun _ ↦ norm_nonneg _
    rw [Pi.mul_apply,Real.norm_of_nonneg (mul_nonneg hv (norm_nonneg _)),mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (hm g) hv
  · exact ae_of_all _ fun g ↦ (summable_norm_iff.mp (W.sum_norm hs hb g)).hasSum.mul_right _

end Weight

end BMSZ.Analysis.StarExact.Decay
