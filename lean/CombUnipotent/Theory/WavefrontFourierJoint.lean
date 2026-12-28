import CombUnipotent.Theory.WavefrontFourierWeight

/-! # Integration of affine restrictions with properness in two variables -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology Module
open scoped Classical ContDiff SchwartzMap FourierTransform RealInnerProductSpace

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace P]
    {μ : Measure P} {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

variable [TopologicalSpace P] [OpensMeasurableSpace P] [SecondCountableTopology P]

theorem affine_uniform (φ : 𝓢(H,ℂ)) (A : P → E →L[ℝ] H) (b : P → H)
    (hA : Continuous A) (hb : Continuous b)
    (w : P → ℝ) (hw : ∀ p, 0 < w p) (d : ℕ) (hw' : Integrable (fun p ↦ (w p ^ d)⁻¹) μ)
    {D B M : ℝ} (hD : 0 ≤ D) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hd : ∀ x p, ‖x‖ ≤ D * (1 + ‖A p x + b p‖))
    (he : ∀ x p, w p ≤ B * (1 + ‖A p x + b p‖)) (hm : ∀ p, ‖A p‖ ≤ M) :
    UniformFamily μ (affinePull φ A b) := by
  refine ⟨fun p ↦ (φ.smooth ⊤).comp ((A p).contDiff.add contDiff_const),
    fun n x ↦ (affine_continuous φ A b hA hb n x).aestronglyMeasurable,fun k n ↦ ?_⟩
  obtain ⟨Q,hQ⟩ := weight_jet φ (k+d) n
  refine ⟨_,hw'.const_mul (D^k * B^d * M^n * Q),fun x p ↦ ?_⟩
  rw [affine_jet]
  let L := iteratedFDeriv ℝ n φ (A p x + b p)
  have h := L.norm_compContinuousLinearMap_le (fun _ ↦ A p)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
  exact weight_arithmetic (norm_nonneg x) (hw p) (by positivity) (norm_nonneg L)
    hD hB hM (hd x p) (he x p)
    (h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hm p) n)
      (norm_nonneg L))) (hQ _)

end BMSZ.Theory.WavefrontRow.Incidence.Germs
