import CombUnipotent.Theory.WavefrontFourierRelated

/-! # A unitary parameter factor preserves all jet bounds -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology Module
open scoped Classical ContDiff SchwartzMap FourierTransform RealInnerProductSpace

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace P]
    {μ : Measure P} {f : P → E → ℂ}

theorem UniformFamily.modulated (h : UniformFamily μ f)
    (g : P → ℂ) (hg : AEStronglyMeasurable g μ) (hu : ∀ p, ‖g p‖ = 1) :
    UniformFamily μ (fun p x ↦ f p x * g p) := by
  have e (n : ℕ) (x : E) : jet (fun p x ↦ f p x * g p) n x =
      fun p ↦ g p • jet f n x p := by
    funext p
    have hx : ContDiffAt ℝ n (f p) x := ((h.regular p).of_le (by simp)).contDiffAt
    change iteratedFDeriv ℝ n (fun x ↦ f p x * g p) x = _
    rw [show (fun x ↦ f p x * g p) = fun x ↦ g p • f p x by funext x; exact mul_comm _ _]
    exact iteratedFDeriv_const_smul_apply' hx
  refine ⟨fun p ↦ (h.regular p).mul contDiff_const,fun n x ↦ ?_,fun k n ↦ ?_⟩
  · rw [e]
    exact hg.smul (h.measurable n x)
  simpa only [e,norm_smul,hu,one_mul] using h.decay k n

end BMSZ.Theory.WavefrontRow.Incidence.Germs
