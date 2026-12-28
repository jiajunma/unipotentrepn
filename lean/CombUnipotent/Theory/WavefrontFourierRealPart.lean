import CombUnipotent.Theory.WavefrontFourierTransform

/-! # Absolute integrability of the transformed slice and its real part -/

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

variable (κ : Measure C.compactGroup) [IsFiniteMeasure κ]
    (ν : Measure (realRadical C P)) [ν.IsAddHaarMeasure]
    (μ : Measure (realLie C)) [μ.IsAddHaarMeasure]

theorem transform_integrable (φ : 𝓢(Chart V,ℂ)) (x : realBlocks hp) :
    Integrable (fun p ↦ complexTransform (realLie C) μ φ (act x.val (productVariables C P p)))
      (κ.prod ν) := by
  obtain ⟨ψ,hψ⟩ := transform_extension μ φ
  refine ((slice_uniform hp κ ν ψ).value x).congr (Eventually.of_forall fun p ↦ ?_)
  exact hψ _ (real_act _ x.prop.1)

theorem real_average (φ : 𝓢(Chart V,ℂ)) (x : realBlocks hp) :
    (∫ v, fourier (ambientHaar μ) φ (act x.val v) ∂verticalMeasure κ ν) =
      (∫ k, (∫ y, complexTransform (realLie C) μ φ (compactConj k (x.val + y.val)) ∂ν)
        ∂κ).re := by
  have h := transform_integrable hp κ ν μ φ x
  rw [verticalMeasure,integral_map_equiv]
  simp only [fourier_complex]
  refine (integral_re h).trans ?_
  refine congrArg Complex.re ((integral_prod _ h).trans ?_)
  apply integral_congr_ae
  refine Eventually.of_forall fun k ↦ ?_
  apply integral_congr_ae
  refine Eventually.of_forall fun y ↦ ?_
  exact congrArg (complexTransform (realLie C) μ φ) (compactConj_prod (k,y) x.val).symm

end BMSZ.Theory.WavefrontRow.Incidence.Germs
