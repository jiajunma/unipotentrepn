import CombUnipotent.Analysis.OpenCellGeometryKernelSchwartzPower

/-! # The two-sided height of a proper finite-dimensional representation -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open Kernel MeasureTheory Filter Topology Metric
open scoped Classical

namespace Packing
variable {H D : Type*} [Group H] [NormedAddCommGroup D] [NormedSpace ℝ D]
  (B : H →* (D →L[ℝ] D))


def graph (h : H) := (B h,B h⁻¹)

def size (h : H) := wt (graph B h)

theorem size_inv (h) : size B h⁻¹ = size B h := by
  simp only [size,wt,graph,inv_inv,Prod.norm_mk,max_comm]

theorem size_one (h) : 1 ≤ size B h := wt_one _

theorem size_pos (h) : 0 < size B h := wt_pos _

theorem norm_le (h) : ‖B h‖ ≤ size B h := by
  unfold size wt graph
  rw [Prod.norm_mk]
  exact (le_max_left ..).trans (le_add_of_nonneg_left zero_le_one)

theorem size_mul (g h) : size B (g*h) ≤ size B g * size B h := by
  have hp : ‖graph B (g*h)‖ ≤ ‖graph B g‖ * ‖graph B h‖ := by
    simp only [graph,mul_inv_rev,map_mul,Prod.norm_mk]
    apply max_le
    · exact (norm_mul_le _ _).trans (mul_le_mul (le_max_left ..) (le_max_left ..)
        (norm_nonneg _) ((norm_nonneg _).trans (le_max_left ..)))
    · rw [mul_comm (max ..)]
      exact (norm_mul_le _ _).trans (mul_le_mul (le_max_right ..) (le_max_right ..)
        (norm_nonneg _) ((norm_nonneg _).trans (le_max_left ..)))
  unfold size wt
  linarith [norm_nonneg (graph B g),norm_nonneg (graph B h)]

theorem relative_left (s t) :
    ‖B (s⁻¹*t)‖ ≤ 1 + ‖graph B s‖ * dist (graph B s) (graph B t) := by
  have h : B (s⁻¹*t) = 1 + B s⁻¹ * (B t - B s) := by
    rw [map_mul,mul_sub,← map_mul,← map_mul,inv_mul_cancel,map_one,add_sub_cancel]
  rw [h,dist_eq_norm]
  apply norm_add_le_of_le ContinuousLinearMap.norm_id_le
  refine (norm_mul_le _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (norm_nonneg _))
  · rw [graph,Prod.norm_mk]
    exact le_max_right ..
  · rw [norm_sub_rev,Prod.norm_def]
    exact le_max_left ..

theorem relative_graph : Relative (graph B) := by
  intro s t
  rw [graph,Prod.norm_mk,mul_inv_rev,inv_inv]
  apply max_le
  · exact (relative_left B s t).trans (by gcongr; exact le_add_of_nonneg_right (norm_nonneg _))
  · rw [dist_comm]
    exact (relative_left B t s).trans (by gcongr; exact le_add_of_nonneg_left (norm_nonneg _))

variable [TopologicalSpace H] [MeasurableSpace H] [OpensMeasurableSpace H]
  [MeasurableMul H] [FiniteDimensional ℝ D] (μ : Measure H)
  [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ] [SFinite μ]

theorem size_integrable (hp : IsProperMap (graph B)) :
    ∃ k : ℕ, Integrable (fun h ↦ (size B h ^ k)⁻¹) μ := by
  let := borel (D →L[ℝ] D)
  have : BorelSpace (D →L[ℝ] D) := ⟨rfl⟩
  exact inverse_power μ hp (relative_graph B)

end Packing
end BMSZ.Analysis.OpenCell.Induction
