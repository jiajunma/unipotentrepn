import CombUnipotent.Theory.WavefrontFourierSections

/-! # The positive oscillatory factor and absolute integrability -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology Module
open scoped Classical ContDiff SchwartzMap FourierTransform RealInnerProductSpace

def phase (t : ℝ) : ℂ := Complex.exp (t * Complex.I)

theorem phase_add (s t : ℝ) : phase (s+t) = phase s * phase t := by
  simp only [phase,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem phase_norm (t : ℝ) : ‖phase t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

theorem phase_continuous : Continuous phase := by unfold phase; fun_prop

theorem integrable_phase {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X → ℂ}
    (hf : Integrable f μ) {g : X → ℝ} (hg : Measurable g) :
    Integrable (fun x ↦ f x * phase (g x)) μ := by
  refine hf.norm.mono'
    (hf.aestronglyMeasurable.mul (phase_continuous.measurable.comp hg).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul,phase_norm,mul_one]

theorem schwartz_phase {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
    (μ : Measure X) [μ.IsAddHaarMeasure] (φ : 𝓢(X,ℂ))
    {g : X → ℝ} (hg : Continuous g) :
    Integrable (fun x ↦ φ x * phase (g x)) μ :=
  integrable_phase φ.integrable hg.measurable

def subTest {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Submodule ℝ X) (φ : 𝓢(X,ℂ)) : 𝓢(S,ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ S.subtypeL.hasTemperateGrowth
    S.subtypeₗᵢ.isometry.antilipschitzWith φ

end BMSZ.Theory.WavefrontRow.Incidence.Germs
