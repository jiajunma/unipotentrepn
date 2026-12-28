import CombUnipotent.Theory.WavefrontFourierExtension

/-! # Converting a real bilinear phase to the convention of the Fourier transform -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology Module
open scoped Classical ContDiff SchwartzMap FourierTransform RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

theorem frequency (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hB : ∀ y, (∀ x, B x y = 0) → y = 0) :
    ∃ u : E ≃L[ℝ] E, ∀ x y, 2 * Real.pi * ⟪x,u y⟫ = B x y := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let R : E ≃ₗ[ℝ] (E →L[ℝ] ℝ) := (InnerProductSpace.toDual ℝ E).toLinearEquiv
  let T : E →ₗ[ℝ] E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap.toLinearMap.comp B.flip
  let U := R.symm.toLinearMap.comp ((2 * Real.pi)⁻¹ • T)
  have h (x y : E) : 2 * Real.pi * ⟪x,U y⟫ = B x y := by
    rw [real_inner_comm]
    have he : R (U y) = (2 * Real.pi)⁻¹ • T y := R.apply_symm_apply _
    change 2 * Real.pi * R (U y) x = _
    rw [he]
    change 2 * Real.pi * ((2 * Real.pi)⁻¹ * B x y) = _
    rw [mul_inv_cancel_left₀ (by positivity)]
  have hi : Function.Injective U := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro y hy
    apply hB
    intro x
    rw [← h,show U y = 0 from hy,inner_zero_right,mul_zero]
  exact ⟨(LinearEquiv.ofInjectiveEndo U hi).toContinuousLinearEquiv,h⟩

end BMSZ.Theory.WavefrontRow.Incidence.Germs
