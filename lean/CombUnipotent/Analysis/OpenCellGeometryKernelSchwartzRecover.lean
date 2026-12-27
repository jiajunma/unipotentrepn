import CombUnipotent.Analysis.OpenCellGeometryKernelSchwartzPatch

/-! # The exact average of a lifted patch -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open Kernel MeasureTheory Filter Topology Metric
open scoped Classical

namespace Packing
open ContDiff

variable {H S I Y₀ V : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [Group S] [TopologicalSpace S]
  [TopologicalSpace Y₀] [T2Space Y₀] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {pr : H → Y₀} {η : S →* H} {θ : S → ℂ} {P : Bundle pr I V}
variable [MeasurableSpace S] {ds : Measure S}

omit [IsTopologicalGroup H] [TopologicalSpace S] in
theorem Cosets.recover (Q : Cosets P η θ)
    {t : H → ℝ} {b : ℝ → ℂ} (hn : ∀ r : S, (∫ s, b (t (η (s⁻¹ * r))) ∂ds) = 1)
    (i : I) {f : V → ℂ} (hf : HasCompactSupport f) (hd : ContDiff ℝ ∞ f) (y : H) :
    average ds η θ (patch P i t b f) y = P.extend i (P.factor i) f y := by
  let u := P.extend i (P.factor i) f
  have h (s) : θ s * patch P i t b f (η s⁻¹ * y) =
      b (t (η s⁻¹ * coord P i y)) * u y := by
    have hv : u (η s⁻¹*y) = P.C (η s⁻¹*y) y * u y :=
      (P.smooth_extension i hf hd).1 _ _ (Q.left s⁻¹ y)
    change θ s * (b (t (coord P i (η s⁻¹ * y))) * u (η s⁻¹ * y)) = _
    rw [Q.coord_left,hv,mul_left_comm,← mul_assoc (θ s),Q.normalized,one_mul]
  unfold average
  simp_rw [h]
  rw [integral_mul_const]
  by_cases hy : pr y ∈ P.U i
  · obtain ⟨s,hs⟩ := Q.exists_coord i hy
    have he : coord P i y = η s := mul_inv_eq_of_eq_mul hs
    simp_rw [he,← map_mul]
    rw [hn,one_mul]
  · simp [u,Bundle.extend,hy]

end Packing
end BMSZ.Analysis.OpenCell.Induction
