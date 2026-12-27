import CombUnipotent.Theory.FineStage

/-! # Haar-averaged Gram matrices for a compact family of real transformations -/

noncomputable section

namespace BMSZ.Theory.FineMaximal
open MeasureTheory Matrix
open scoped Classical Matrix.Norms.Operator

variable {I K : Type} [Fintype I] [DecidableEq I] [Group K]
    [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (m : K →* Matrix I I ℝ) (hc : Continuous m)

/-- Average with respect to a Haar measure on the compact group.
No identification with the measure of a section model is needed. -/
def gram := ∫ k : K, m k * (m k)ᵀ ∂Measure.haar

omit [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
theorem gram_continuous (hc : Continuous m) : Continuous (fun k ↦ m k * (m k)ᵀ) :=
  hc.mul hc.matrix_transpose

include hc

theorem invariant (k : K) : m k * gram m * (m k)ᵀ = gram m := by
  let L : Matrix I I ℝ →L[ℝ] Matrix I I ℝ :=
    LinearMap.toContinuousLinearMap
      ((LinearMap.mulRight ℝ (m k)ᵀ).comp (LinearMap.mulLeft ℝ (m k)))
  have he := L.integral_comp_comm
    ((gram_continuous m hc).integrable_of_hasCompactSupport (μ := Measure.haar)
      (HasCompactSupport.of_compactSpace _))
  refine he.symm.trans ?_
  rw [gram,← integral_mul_left_eq_self (fun h ↦ m h * (m h)ᵀ) k]
  apply integral_congr_ae
  filter_upwards with g
  change m k * (m g * (m g)ᵀ) * (m k)ᵀ = m (k*g) * (m (k*g))ᵀ
  rw [map_mul,Matrix.transpose_mul,mul_assoc,mul_assoc,mul_assoc]

theorem positive (i : I) : 0 < gram m i i := by
  let f (g : K) := (m g * (m g)ᵀ) i i
  let L : Matrix I I ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ i i)
  have he : (∫ k : K, f k ∂Measure.haar) = gram m i i :=
    L.integral_comp_comm ((gram_continuous m hc).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  rw [← he]
  have hf : Continuous f := (gram_continuous m hc).matrix_elem _ _
  apply integral_pos_of_integrable_nonneg_ne_zero (x := 1) hf
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  · intro k
    change 0 ≤ (m k * (m k)ᵀ) i i
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
  · simp [f]

end BMSZ.Theory.FineMaximal
