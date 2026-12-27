import CombUnipotent.Analysis.OpenCellGeometryKernelSchwartz

/-! # Continuity of evaluations from the scalar function space before averaging -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open Kernel MeasureTheory Filter Topology Metric
open scoped Classical

namespace Packing

variable {S L : Type*} [MeasurableSpace S] {ds : Measure S}
  [AddCommGroup L] [Module ℂ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
  [BarrelledSpace ℂ L]

theorem continuous_integral (Φ : S → L →L[ℂ] ℂ)
    (hm : ∀ v, AEStronglyMeasurable (fun s ↦ Φ s v) ds)
    (r : S → ℝ) (hp : ∀ s, 0 < r s) (hi : Integrable (fun s ↦ (r s)⁻¹) ds)
    (h : ∀ v, ∃ C : ℝ, ∀ s, r s * ‖Φ s v‖ ≤ C) :
    Continuous (fun v ↦ ∫ s, Φ s v ∂ds) := by
  let P (s : S) : Seminorm ℂ L := (normSeminorm ℂ ℂ).comp ((r s : ℂ) • (Φ s).toLinearMap)
  have he (s : S) (v : L) : P s v = r s * ‖Φ s v‖ := by
    change ‖(r s : ℂ) • Φ s v‖ = _
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (hp _).le]
  have hc (s) : Continuous (P s) := by
    rw [funext (he s)]
    exact continuous_const.mul (Φ s).continuous.norm
  have hb : BddAbove (Set.range P) := by
    rw [Seminorm.bddAbove_range_iff]
    intro v
    obtain ⟨C,hC⟩ := h v
    exact ⟨C,by rintro _ ⟨s,rfl⟩; exact (he s v).trans_le (hC s)⟩
  let p : Seminorm ℂ L := ⨆ s, P s
  have ht : Continuous p := by
    unfold p
    rw [Seminorm.coe_iSup_eq hb]
    exact Seminorm.continuous_iSup P hc hb
  have hd (v s) : ‖Φ s v‖ ≤ p v * (r s)⁻¹ := by
    rw [le_mul_inv_iff₀ (hp _),mul_comm,← he]
    exact (le_ciSup hb s) v
  have hv (v) : Integrable (fun s ↦ Φ s v) ds :=
    (hi.const_mul _).mono' (hm v) (Eventually.of_forall (hd v))
  apply continuous_iff_continuousAt.mpr
  intro v
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  let C := ∫ s, (r s)⁻¹ ∂ds
  have hn : Continuous (fun w ↦ p (w-v) * C) :=
    (ht.comp (continuous_id.sub continuous_const)).mul continuous_const
  filter_upwards [hn.continuousAt.eventually
    (gt_mem_nhds (show p (v-v) * C < ε by simpa using hε))] with w hw
  rw [dist_eq_norm,← integral_sub (hv w) (hv v)]
  have hb := norm_integral_le_of_norm_le (hi.const_mul _) (Eventually.of_forall (hd (w-v)))
  simp only [map_sub,integral_const_mul] at hb
  exact hb.trans_lt hw

end Packing
end BMSZ.Analysis.OpenCell.Induction
