import CombUnipotent.Theory.WavefrontFourierDifferentiate

/-! # An integral of a uniformly decreasing family is Schwartz -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology Module
open scoped Classical ContDiff SchwartzMap FourierTransform RealInnerProductSpace

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace P]
    {μ : Measure P} {f : P → E → ℂ}

variable [CompleteSpace E]

def UniformFamily.mean (h : UniformFamily μ f) : 𝓢(E,ℂ) where
  toFun x := ∫ p, f p x ∂μ
  smooth' := by
    have hd (n : ℕ) : Differentiable ℝ (iteratedFDeriv ℝ n (fun x ↦ ∫ p, f p x ∂μ)) := by
      rw [h.iterated n]
      exact fun x ↦ (h.derivative n x).differentiableAt
    exact contDiff_iff_continuous_differentiable.mpr
      ⟨fun n _ ↦ (hd n).continuous,fun n _ ↦ hd n⟩
  decay' k n := by
    obtain ⟨b,hb,he⟩ := h.decay k n
    refine ⟨∫ p, b p ∂μ,fun x ↦ ?_⟩
    rw [h.iterated]
    calc
      _ ≤ ‖x‖ ^ k * ∫ p, ‖jet f n x p‖ ∂μ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
      _ ≤ _ := by
        rw [← integral_const_mul]
        exact integral_mono (((h.integrable n x).norm).const_mul _) hb (he x)

theorem UniformFamily.mean_apply (h : UniformFamily μ f) (x : E) :
    h.mean x = ∫ p, f p x ∂μ := rfl

end BMSZ.Theory.WavefrontRow.Incidence.Germs
