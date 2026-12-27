import CombUnipotent.Analysis.OpenCellGeometryKernelSchwartzEvaluation

/-! # The scalar source, in the left-translation convention of Chen and Sun (43) -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open Kernel MeasureTheory Filter Topology Metric
open scoped Classical

namespace Packing
open ContDiff

variable {H S D L F T J : Type*} [Group H] [TopologicalSpace H] [Group S] [MeasurableSpace S]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [AddCommGroup L] [Module ℂ L] [UniformSpace L] [IsUniformAddGroup L]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  {B : H →* (D →L[ℝ] D)} {η : S →* H} {ds : Measure S} {θ : S → ℂ}
  {q : J → T → H} {v : F → H → ℂ}

/-- Only the continuous point evaluations, the zeroth-order Schwartz
bounds and inclusion of compact smooth functions are used on L. The
maps q are charts on H in the right-translation convention. -/
structure Source (L : Type*) [AddCommGroup L] [Module ℂ L] [UniformSpace L]
    (B : H →* (D →L[ℝ] D)) (η : S →* H) (ds : Measure S)
    (θ : S → ℂ) (q : J → T → H) (v : F → H → ℂ) where
  sample : H → L →L[ℂ] ℂ
  continuous : ∀ u, Continuous (fun h ↦ sample h u)
  decay : ∀ u, Decays B (fun h ↦ sample h u)
  compact : ∀ f : H → ℂ, HasCompactSupport f →
    (∀ j, ContDiff ℝ ∞ (fun x ↦ f ((q j x)⁻¹))) → ∃ u, ∀ h, sample h u = f h
  map : L →L[ℂ] F
  onto : Function.Surjective map
  formula : ∀ u y, v (map u) y = ∫ s, θ s * sample (y⁻¹ * η s) u ∂ds
  separate : Function.Injective v

namespace Source
variable (Z : Source L B η ds θ q v)

omit [IsUniformAddGroup L] [IsUniformAddGroup F] in
theorem average_eq (u : L) (y : H) :
    v (Z.map u) y = average ds η θ (fun h ↦ Z.sample h⁻¹ u) y := by
  simp only [Z.formula,average,mul_inv_rev,map_inv η,inv_inv]

omit [IsUniformAddGroup L] [IsUniformAddGroup F] in
theorem inverse_decay (u : L) : Decays B (fun h ↦ Z.sample h⁻¹ u) := by
  intro n
  obtain ⟨C,hC⟩ := Z.decay u n
  exact ⟨C,fun h ↦ by simpa only [size_inv] using hC h⁻¹⟩

omit [IsUniformAddGroup L] [IsUniformAddGroup F] in
theorem weighted (hθ : Polynomial B η θ) (y : H) (k : ℕ) (u : L) :
    ∃ C : ℝ, ∀ s, size B (η s)^k * ‖θ s * Z.sample (y⁻¹ * η s) u‖ ≤ C := by
  obtain ⟨d,T,hT,ht⟩ := hθ
  obtain ⟨R,hr⟩ := Z.decay u (k+d)
  refine ⟨T * size B y ^ (k+d) * R,fun s ↦ ?_⟩
  let z := y⁻¹ * η s
  have hs : size B (η s) ≤ size B y * size B z := by
    simpa only [z,mul_inv_cancel_left] using size_mul B y z
  have hu := size_pos B (η s)
  have hv := size_pos B y
  rw [norm_mul]
  calc
    _ ≤ size B (η s)^k * (T * size B (η s)^d * ‖Z.sample z u‖) := by
      unfold z
      gcongr
      exact ht s
    _ = T * size B (η s)^(k+d) * ‖Z.sample z u‖ := by rw [pow_add]; ring
    _ ≤ T * (size B y * size B z)^(k+d) * ‖Z.sample z u‖ := by gcongr
    _ = T * size B y^(k+d) * (size B z^(k+d) * ‖Z.sample z u‖) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hr z) (by positivity)

end Source
end Packing
end BMSZ.Analysis.OpenCell.Induction
