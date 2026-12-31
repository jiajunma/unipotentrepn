import CombUnipotent.Theory.WavefrontFourierBare

/-! # The transformed function restricted to the real algebra is Schwartz -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical SchwartzMap FourierTransform ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel

theorem trace_frequency (C : ClassicalSpace V) :
    ∃ u : realLie C ≃L[ℝ] realLie C,
      ∀ x y, 2 * Real.pi * inner ℝ x (u y) = pairing x.val y.val := by
  apply frequency (E := realLie C) (restrictPhase (realLie C) LinearMap.id)
  intro y hy
  exact Subtype.ext (tracePhase_right C y.val y.prop (fun x hx ↦ hy ⟨x,hx⟩))

theorem transform_in_coordinates {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (F : 𝓢(E,ℂ)) (B : E → E → ℝ) (u : E ≃L[ℝ] E)
    (hu : ∀ x y, 2 * Real.pi * inner ℝ x (u y) = B x y) :
    ∃ G : 𝓢(E,ℂ), ∀ y, G y = ∫ x, F x * phase (B x y) ∂μ := by
  let c := μ.addHaarScalarFactor volume
  have hm : μ = c • volume := Measure.isAddLeftInvariant_eq_smul_of_innerRegular μ volume
  let G := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ u (𝓕⁻ F)
  refine ⟨((c : ℝ) : ℂ) • G,fun t ↦ ?_⟩
  change ((c : ℝ) : ℂ) * 𝓕⁻ F (u t) = _
  rw [hm,integral_smul_nnreal_measure,← SchwartzMap.fourierInv_coe,Real.fourierInv_eq']
  apply congrArg (fun a : ℂ ↦ ((c : ℝ) : ℂ) * a)
  apply integral_congr_ae
  refine Eventually.of_forall fun z ↦ ?_
  simp only [hu,smul_eq_mul]
  exact mul_comm _ _

theorem transform_extension (μ : Measure (realLie C)) [μ.IsAddHaarMeasure]
    (φ : 𝓢(Chart V,ℂ)) :
    ∃ ψ : 𝓢(Chart V,ℂ), ∀ y ∈ realLie C, ψ y = complexTransform (realLie C) μ φ y := by
  obtain ⟨u,hu⟩ := trace_frequency C
  obtain ⟨G,hG⟩ := transform_in_coordinates μ (subTest (realLie C) φ)
    (fun x y ↦ pairing x.val y.val) u hu
  obtain ⟨ψ,hψ⟩ := schwartz_extension (realLie C) G
  exact ⟨ψ,fun y hy ↦ (hψ ⟨y,hy⟩).trans (hG _)⟩

end BMSZ.Theory.WavefrontRow.Incidence.Germs
