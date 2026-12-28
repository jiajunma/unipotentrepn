import CombUnipotent.Theory.WavefrontFourierNormalize

/-! # The complex Fourier slice before compact averaging -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical SchwartzMap ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel

variable (hp : Isotropic C P)

def complexTransform (S : Submodule ℝ (Chart V)) (μ : Measure S)
    (φ : 𝓢(Chart V,ℂ)) (y : Chart V) : ℂ :=
  ∫ x, φ x.val * phase (pairing x.val y) ∂μ

theorem fourier_complex (S : Submodule ℝ (Chart V)) (μ : Measure S)
    (φ : 𝓢(Chart V,ℂ)) (y : Chart V) :
    fourier (ambientHaar μ) φ y = (complexTransform S μ φ y).re := by
  have e : MeasurableEmbedding (Subtype.val : S → Chart V) :=
    MeasurableEmbedding.subtypeVal S.isClosed_of_finiteDimensional.measurableSet
  exact congrArg Complex.re (e.integral_map (μ := μ)
    (fun x ↦ φ x * phase (pairing x y)))

variable (η : Measure (realBlocks hp)) [η.IsAddHaarMeasure]
    (ν : Measure (realRadical C P)) [ν.IsAddHaarMeasure]
    (U : realRadical C P ≃L[ℝ] realRadical C P)
    (hU : ∀ z y, 2 * Real.pi * inner ℝ z (U y) = radicalPhase C P z y)

include hU in
theorem bare_slice (φ : 𝓢(Chart V,ℂ)) (x : realBlocks hp) :
    (∫ y, complexTransform (realLie C) (normalizedHaar hp η ν U) φ (x.val + y.val) ∂ν) =
      ∫ p, φ (p.1.val + p.2.val) * phase (leviPhase hp p.1 x) ∂η.prod ν := by
  let f := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (transversal hp) (subTest (realLie C) φ)
  have hg : Continuous (fun p : realBlocks hp × realRadical C P ↦ leviPhase hp p.1 x) :=
    ((leviPhase hp).flip x).continuous_of_finiteDimensional.comp continuous_fst
  refine Eq.trans ?_ ((transverse_inversion (η.prod ν) ν U f hg (radicalPhase C P) hU).trans ?_)
  · apply integral_congr_ae
    refine Eventually.of_forall fun y ↦ ?_
    let m := transverseMeasure (η.prod ν) ν U
    refine (integral_map_equiv (μ := m) (transversal hp).toHomeomorph.toMeasurableEquiv
      (fun v ↦ φ v.val * phase (pairing v.val (x.val + y.val)))).trans ?_
    apply integral_congr_ae
    refine Eventually.of_forall fun p ↦ ?_
    exact congrArg (fun t ↦ f p * phase t) (transversal_phase hp p x y)
  · apply integral_congr_ae
    refine Eventually.of_forall fun p ↦ ?_
    exact congrArg (fun v ↦ φ v * phase (leviPhase hp p.1 x)) (transversal_zero hp p.1 p.2)

end BMSZ.Theory.WavefrontRow.Incidence.Germs
