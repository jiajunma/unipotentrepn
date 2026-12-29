import CombUnipotent.Analysis.SchwartzReconstruction
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Weighted square integrability in the wave packet coordinates

An integrable reciprocal power of the polynomial weight is also
square integrable. A scalar integral controlled by a product of
two such square integrable functions admits the Hilbert norm bound.
-/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.Kernel
open Real MeasureTheory Topology Filter OpenCell.Kernel
open scoped InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem weight_square (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
    ∃ m : ℕ, MemLp (fun z : V × V ↦ (wt z ^ m)⁻¹) 2 := by
  let m := (volume : Measure (V × V)).integrablePower
  let b (z : V × V) := (wt z ^ m)⁻¹
  have hi : Integrable b := by
    have : (volume : Measure (V × V)).IsAddHaarMeasure := by
      rw [Measure.volume_eq_prod]
      constructor
    have h := Measure.integrable_pow_neg_integrablePower (volume : Measure (V × V))
    have he (z : V × V) : b z = (1 + ‖z‖)^(-(m:ℝ)) := by
      rw [Real.rpow_neg (by positivity),Real.rpow_natCast]; rfl
    rw [funext he]
    exact h
  refine ⟨m,(memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mpr ?_⟩
  refine hi.mono' (hi.aestronglyMeasurable.pow 2) (Eventually.of_forall fun z ↦ ?_)
  have h : 0 ≤ b z := inv_nonneg.mpr (pow_nonneg (wt_pos z).le _)
  have h' : b z ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (wt_one _))
  rw [Real.norm_of_nonneg (sq_nonneg _),sq]
  exact mul_le_of_le_one_right h h'

theorem product_estimate {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {b : Z → ℝ} {F G : Z → ℂ} (hb : MemLp b 2 μ) (hf : MemLp F 2 μ)
    (hg : Integrable G μ) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ z, ‖G z‖ ≤ C * (b z * ‖F z‖)) :
    ‖∫ z, G z ∂μ‖ ≤ C * ‖hb.toLp b‖ * ‖hf.toLp F‖ := by
  let v := hf.norm.toLp (fun z ↦ ‖F z‖)
  have hv : ‖v‖ ≤ ‖hf.toLp F‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hf.coeFn_toLp,hf.norm.coeFn_toLp] with z hz hz'
    change ‖hf.norm.toLp _ z‖ ≤ _
    rw [hz,hz',Real.norm_of_nonneg (norm_nonneg _)]
  have he : (∫ z, b z * ‖F z‖ ∂μ) = ⟪hb.toLp b,v⟫_ℝ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hb.coeFn_toLp,hf.norm.coeFn_toLp] with z hz hz'
    change _ = ⟪hb.toLp b z,hf.norm.toLp _ z⟫_ℝ
    rw [hz,hz',Real.inner_apply]
  refine (norm_integral_le_integral_norm G).trans ?_
  refine (integral_mono hg.norm ((hb.integrable_mul hf.norm).const_mul C) h).trans ?_
  change (∫ z, C * (b z * ‖F z‖) ∂μ) ≤ _
  rw [integral_const_mul,he,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left hv (norm_nonneg _))) hc

end BMSZ.Analysis.Heisenberg.Kernel
