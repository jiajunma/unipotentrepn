import CombUnipotent.Theory.WavefrontFourierMagnitude

/-! # A partial oscillatory integral is Schwartz -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology Module
open scoped Classical ContDiff SchwartzMap FourierTransform RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E]

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
    (μ : Measure P) [μ.IsAddHaarMeasure]

omit [MeasurableSpace E] [BorelSpace E] in
theorem partial_schwartz (φ : 𝓢(E × P,ℂ)) {g : P → ℝ} (hg : Continuous g) :
    ∃ G : 𝓢(E,ℂ), ∀ z, G z = ∫ p, φ (z,p) * phase (g p) ∂μ := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have h := (product_uniform μ φ).modulated (fun p ↦ phase (g p))
    (phase_continuous.comp hg).aestronglyMeasurable (fun _ ↦ phase_norm _)
  exact ⟨h.mean,fun z ↦ rfl⟩

theorem partial_transform (φ : 𝓢(E × P,ℂ)) {g : P → ℝ} (hg : Continuous g)
    (G : 𝓢(E,ℂ)) (hG : ∀ z, G z = ∫ p, φ (z,p) * phase (g p) ∂μ) (v : E) :
    (∫ p, φ p * phase (g p.2 + 2 * Real.pi * ⟪p.1,v⟫) ∂volume.prod μ) = 𝓕⁻ G v := by
  have hi := schwartz_phase (volume.prod μ) φ
    (g := fun p : E × P ↦ g p.2 + 2 * Real.pi * ⟪p.1,v⟫) (by fun_prop)
  rw [integral_prod _ hi,← SchwartzMap.fourierInv_coe,Real.fourierInv_eq']
  apply integral_congr_ae
  refine Eventually.of_forall fun z ↦ ?_
  simp only [phase_add,← mul_assoc,integral_mul_const,hG,smul_eq_mul]
  exact mul_comm _ _

end BMSZ.Theory.WavefrontRow.Incidence.Germs
