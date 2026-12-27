import CombUnipotent.Analysis.OpenCellGeometryKernelSchwartzTests

/-! # The G-volume estimate and properness without Cartan coordinates -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open Kernel MeasureTheory Filter Topology Metric
open scoped Classical

namespace Packing
variable {G H S U D : Type*} [Group G] [Group H] [Group S]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {A : G → U →L[ℝ] U} {B : H →* (D →L[ℝ] D)} {ι : G →* H} {η : S →* H}
variable [TopologicalSpace G] [TopologicalSpace H] [FiniteDimensional ℝ D]
  [MeasurableSpace G] [MeasurableMul G] [OpensMeasurableSpace G] {μ : Measure G}
  [μ.IsMulLeftInvariant] [SFinite μ] [IsFiniteMeasureOnCompacts μ]

namespace Blocks
variable (P : Blocks A B ι η)

include P in
omit [MeasurableSpace G] [MeasurableMul G] [OpensMeasurableSpace G] in
theorem proper (hp : IsProperMap (graph B)) (hi : IsProperMap ι)
    {t : G → ℝ} (ht : Continuous t) (h : ∀ g, ‖A g‖ ≤ t g) : IsProperMap t := by
  obtain ⟨C,hC,hg⟩ := P.bounded
  refine isProperMap_iff_isCompact_preimage.mpr ⟨ht,fun s hs ↦ ?_⟩
  obtain ⟨R,hR⟩ := hs.bddAbove
  apply ((hp.comp hi).isCompact_preimage (isCompact_closedBall 0 (C * (1+R)))).of_isClosed_subset
    (hs.isClosed.preimage ht)
  intro g hm
  rw [Set.mem_preimage,mem_closedBall,dist_zero_right,Function.comp_apply]
  have h₁ : ‖graph B (ι g)‖ ≤ size B (ι g) := le_add_of_nonneg_left zero_le_one
  exact h₁.trans ((hg g).trans (mul_le_mul_of_nonneg_left
    (add_le_add_right ((h g).trans (hR hm)) 1) hC))

include P in
theorem volume (hp : IsProperMap (graph B)) (hi : IsProperMap ι) (ha : Continuous A) :
    ∃ k : ℕ, Integrable (fun g ↦ (height A g ^ k)⁻¹) μ := by
  obtain ⟨k,hk⟩ := subgroup (ds := μ) hp hi
  obtain ⟨C,hC,hg⟩ := P.bounded
  have hm : Measurable (height A) := (continuous_const.add ha.norm).measurable
  refine ⟨k,(hk.const_mul (C ^ k)).mono' (hm.pow_const k).inv.aestronglyMeasurable ?_⟩
  filter_upwards with g
  have h := pow_le_pow_left₀ (size_pos B (ι g)).le (hg g) k
  rw [mul_pow] at h
  have ha := pow_pos (height_pos A g) k
  have hb := pow_pos (size_pos B (ι g)) k
  rw [Real.norm_of_nonneg (inv_nonneg.mpr ha.le),le_mul_inv_iff₀ hb,inv_mul_le_iff₀ ha,mul_comm]
  exact h

end Blocks
end Packing
end BMSZ.Analysis.OpenCell.Induction
