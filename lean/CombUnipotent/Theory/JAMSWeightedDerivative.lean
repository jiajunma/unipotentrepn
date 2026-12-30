import CombUnipotent.Theory.JAMSCutoffSlope
import CombUnipotent.Theory.JAMSCutoffSlopeProofs
import CombUnipotent.Theory.JAMSCutoffSlopeIdentities
import CombUnipotent.Theory.JAMSCompactDerivative
import CombUnipotent.Theory.JAMSCompactDerivativeProofs
import CombUnipotent.Theory.JAMSCompactDerivativeIdentities

/-! # Left Haar integration with a positive cutoff of a decay weight -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open MeasureTheory Filter Topology Minimal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
  (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
  {h : ℝ → G} {w u v : G → ℝ} {C δ : ℝ}

/-- Truncate by subtraction. Squaring this function gives a test weight
whose variation is bounded to first order by a multiple of itself before squaring. -/
def cutWeight (w : G → ℝ) (δ : ℝ) (g : G) := max (w g - δ) 0

theorem cut_continuous (hw : Continuous w) (δ : ℝ) : Continuous (cutWeight w δ) :=
  (hw.sub continuous_const).max continuous_const

theorem cut_zero (g : G) (hx : w g < δ) : cutWeight w δ g = 0 :=
  max_eq_right (sub_nonpos.mpr hx.le)

theorem cut_integrable (hw : Continuous w)
    (hk : ∀ d : ℝ, 0 < d → IsCompact {g | d ≤ w g}) (hd : 0 < δ)
    (hu : Continuous u) : Integrable (fun g ↦ cutWeight w δ g * u g) μ := by
  apply ((cut_continuous hw δ).mul hu).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (hk δ hd)
  intro g hg
  by_contra hx
  have h₁ : w g < δ := not_le.mp hx
  exact hg (by rw [Pi.mul_apply, cut_zero g h₁, zero_mul])

theorem cut_left_derivative (hh : Continuous h) (h₀ : h 0 = 1)
    (hu : Continuous u) (hv : Continuous v)
    (hd : ∀ t g, HasDerivAt (fun s ↦ u (h s * g)) (v (h t * g)) t)
    (hw : Continuous w) (hk : ∀ d : ℝ, 0 < d → IsCompact {g | d ≤ w g}) (hdlt : 0 < δ) :
    HasDerivAt (fun t ↦ ∫ g, cutWeight w δ g ^ 2 * u (h t * g) ∂μ)
      (∫ g, cutWeight w δ g ^ 2 * v g ∂μ) 0 := by
  have hs := cut_continuous hw δ
  have ht := compact_integral_derivative μ _ (hk δ hdlt) _ _
    (group_shift_continuous _ _ _ hs hu hh)
    (group_shift_continuous _ _ _ hs hv hh)
    (fun t g ↦ (hd t g).const_mul (cutWeight w δ g ^ 2)) 0
  have he (f : G → ℝ) : (∫ g in {g | δ ≤ w g}, cutWeight w δ g ^ 2 * f g ∂μ) =
      ∫ g, cutWeight w δ g ^ 2 * f g ∂μ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro g hg
    have hx : w g < δ := not_le.mp hg
    simp [cut_zero g hx]
  simp only [h₀, one_mul] at ht
  rw [← he v]
  have he' : (fun t ↦ ∫ g, cutWeight w δ g ^ 2 * u (h t * g) ∂μ) =
      fun t ↦ ∫ g in {g | δ ≤ w g}, cutWeight w δ g ^ 2 * u (h t * g) ∂μ :=
    funext fun t ↦ (he (fun g ↦ u (h t * g))).symm
  rw [he']
  exact ht

theorem cut_left_bound (hu : Continuous u)
    (hw : Continuous w) (hp : ∀ g, 0 < w g)
    (hk : ∀ d : ℝ, 0 < d → IsCompact {g | d ≤ w g})
    (hc : 0 ≤ C) (hd : 0 < δ) (a : G) (t : ℝ) (ht : t ≠ 0) (ht' : C * |t| ≤ 1)
    (hrel : ∀ g, |w (a⁻¹ * g) - w g| ≤ C * |t| * w g) :
    |t⁻¹ * ((∫ g, cutWeight w δ g ^ 2 * u (a * g) ∂μ) -
      ∫ g, cutWeight w δ g ^ 2 * u g ∂μ)| ≤
      2 * C * (∫ g, cutWeight w δ g * w g * |u g| ∂μ) +
      |t| * ∫ g in {g | δ / 2 ≤ w g}, C ^ 2 * w g ^ 2 * |u g| ∂μ := by
  rw [haar_shift_cutoff μ (cutWeight w δ) u a, ← integral_const_mul]
  have hs := cut_continuous hw δ
  have he : 0 ≤ C * |t| := mul_nonneg hc (abs_nonneg _)
  apply compact_difference_bound μ _ (hk _ (half_pos hd))
  · exact ((hs.comp (continuous_const.mul continuous_id)).pow 2).mul hu
  · exact (hs.pow 2).mul hu
  · exact continuous_const.mul ((hs.mul hw).mul hu.abs)
  · exact (continuous_const.mul (hw.pow 2)).mul hu.abs
  · intro g hg
    obtain ⟨h₁, h₂⟩ := cutoff_support _ _ _ _ hd (hp g).le he ht' (hrel g) (not_le.mp hg)
    simp [cutWeight, h₁, h₂]
  · intro g
    rw [← sub_mul]
    apply cutoff_error_factor
    apply cutoff_slope_bound ht
    exact cutoff_square_difference (le_max_right _ _) (le_max_right _ _)
      (mul_nonneg he (hp g).le) ((positive_part_difference _ _ _).trans (hrel g))

/-- Only the compactly supported tests are integrated. The functions
and their derivatives can have arbitrary growth away from compact sets. -/
theorem weighted_haar_derivative (hh : Continuous h) (h₀ : h 0 = 1)
    (hi : ∀ t, h (-t) = (h t)⁻¹) (hu : Continuous u) (hv : Continuous v)
    (hd : ∀ t g, HasDerivAt (fun s ↦ u (h s * g)) (v (h t * g)) t)
    (hw : Continuous w) (hp : ∀ g, 0 < w g)
    (hk : ∀ d : ℝ, 0 < d → IsCompact {g | d ≤ w g}) (hc : 0 ≤ C)
    (hrel : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ g, |w (h t * g) - w g| ≤ C * |t| * w g)
    (hdlt : 0 < δ) :
    |∫ g, cutWeight w δ g ^ 2 * v g ∂μ| ≤
      2 * C * ∫ g, cutWeight w δ g * w g * |u g| ∂μ := by
  apply slope_limit_norm (R := ∫ g in {g | δ / 2 ≤ w g}, C ^ 2 * w g ^ 2 * |u g| ∂μ)
    (cut_left_derivative μ hh h₀ hu hv hd hw hk hdlt)
  have hneg : Tendsto (fun t : ℝ ↦ -t) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  filter_upwards [self_mem_nhdsWithin, relative_near_zero C, hneg.eventually hrel]
    with t ht ht' hs
  simp only [hi, abs_neg] at hs
  simp only [h₀, one_mul]
  exact cut_left_bound μ hu hw hp hk hc hdlt (h t) t ht ht' hs

end BMSZ.Theory.Paper.JAMS
