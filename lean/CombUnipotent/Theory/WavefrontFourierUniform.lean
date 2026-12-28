import CombUnipotent.Theory.WavefrontFourierPhases
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Uniform integrable bounds for all derivatives of a Schwartz family -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology Module
open scoped Classical ContDiff SchwartzMap FourierTransform RealInnerProductSpace

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace P]
    {μ : Measure P} {f : P → E → ℂ}

def jet (f : P → E → ℂ) (n : ℕ) (x : E) (p : P) :=
  iteratedFDeriv ℝ n (f p) x

/-- Weighted derivative bounds, uniform in the nonintegrated variable. -/
structure UniformFamily (μ : Measure P) (f : P → E → ℂ) : Prop where
  regular : ∀ p, ContDiff ℝ ∞ (f p)
  measurable : ∀ n x, AEStronglyMeasurable (jet f n x) μ
  decay : ∀ k n : ℕ, ∃ b : P → ℝ, Integrable b μ ∧
    ∀ x p, ‖x‖ ^ k * ‖jet f n x p‖ ≤ b p

theorem UniformFamily.bound (h : UniformFamily μ f) (n : ℕ) :
    ∃ b : P → ℝ, Integrable b μ ∧ ∀ x p, ‖jet f n x p‖ ≤ b p := by
  simpa only [pow_zero,one_mul] using h.decay 0 n

theorem UniformFamily.integrable (h : UniformFamily μ f) (n : ℕ) (x : E) :
    Integrable (jet f n x) μ := by
  obtain ⟨b,hb,he⟩ := h.bound n
  exact hb.mono' (h.measurable n x) (Eventually.of_forall (he x))

theorem UniformFamily.value (h : UniformFamily μ f) (x : E) :
    Integrable (fun p ↦ f p x) μ := by
  exact (continuousMultilinearCurryFin0 ℝ E ℂ).toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp (h.integrable 0 x)

end BMSZ.Theory.WavefrontRow.Incidence.Germs
