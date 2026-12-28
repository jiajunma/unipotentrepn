import CombUnipotent.Theory.WavefrontFourierHaar

/-! # Inversion on an embedded real subspace with an ambient Schwartz test -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology Module
open scoped Classical ContDiff SchwartzMap FourierTransform RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E]

theorem subspace_inversion (S : Submodule ℝ E) (μ : Measure S) [μ.IsAddHaarMeasure]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hB : ∀ y ∈ S, (∀ x ∈ S, B x y = 0) → y = 0)
    (f : E → ℝ) (hd : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    ∃ φ : 𝓢(E,ℂ), ∀ y ∈ S,
      (∫ x, φ x * Complex.exp ((B x y : ℂ) * Complex.I) ∂μ.map Subtype.val) = f y := by
  let B' : S →ₗ[ℝ] S →ₗ[ℝ] ℝ :=
    (LinearMap.llcomp ℝ S E ℝ).flip S.subtype |>.comp (B.comp S.subtype)
  have h : ∀ y, (∀ x, B' x y = 0) → y = 0 := by
    intro y hy
    exact Subtype.ext (hB _ y.prop (fun x hx ↦ hy ⟨x,hx⟩))
  have hS : HasCompactSupport (fun x : S ↦ (f x.val : ℂ)) :=
    (hs.comp_isClosedEmbedding S.isClosed_of_finiteDimensional.isClosedEmbedding_subtypeVal)
      |>.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  let u := hS.toSchwartzMap (Complex.ofRealCLM.contDiff.comp (hd.comp S.subtypeL.contDiff))
  obtain ⟨ψ,hψ⟩ := haar_inversion μ B' h u
  obtain ⟨φ,hφ⟩ := schwartz_extension S ψ
  refine ⟨φ,fun y hy ↦ ?_⟩
  have e : MeasurableEmbedding (Subtype.val : S → E) :=
    MeasurableEmbedding.subtypeVal S.isClosed_of_finiteDimensional.measurableSet
  refine (e.integral_map (μ := μ) _).trans ?_
  simp only [hφ]
  exact hψ ⟨y,hy⟩

end BMSZ.Theory.WavefrontRow.Incidence.Germs
