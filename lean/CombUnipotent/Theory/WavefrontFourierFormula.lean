import CombUnipotent.Theory.WavefrontFourierAverage
import CombUnipotent.Theory.WavefrontFourierRealPart

/-! # The normalized Fourier slice for every real classical form -/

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
    (η : Measure (realBlocks hp)) [η.IsAddHaarMeasure]
    (ν : Measure (realRadical C P)) [ν.IsAddHaarMeasure]

theorem normalized_restriction (U : realRadical C P ≃L[ℝ] realRadical C P)
    (hU : ∀ z y, 2 * Real.pi * inner ℝ z (U y) = radicalPhase C P z y)
    {φ ψ : 𝓢(Chart V,ℂ)} (h : Related hp (verticalMeasure κ ν) φ ψ) (x : realBlocks hp) :
    fourier (ambientHaar η) ψ x.val =
      ∫ v, fourier (ambientHaar (normalizedHaar hp η ν U)) φ (act x.val v)
        ∂verticalMeasure κ ν := by
  rw [fourier_complex,real_average hp κ ν (normalizedHaar hp η ν U) φ x,
    slice_transform hp κ η ν h]
  apply congrArg Complex.re
  apply integral_congr_ae
  refine Eventually.of_forall fun k ↦ ?_
  let f := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (compactConj k) φ
  refine (bare_slice hp η ν U hU f x).symm.trans ?_
  apply integral_congr_ae
  exact Eventually.of_forall fun y ↦
    (compactConj_transform _ φ k (x.val + y.val)).symm

theorem normalized_slice (U : realRadical C P ≃L[ℝ] realRadical C P)
    (hU : ∀ z y, 2 * Real.pi * inner ℝ z (U y) = radicalPhase C P z y) :
    SliceFormula hp (verticalMeasure κ ν) (normalizedHaar hp η ν U) η := by
  intro φ
  obtain ⟨ψ,hψ⟩ := slice_related hp κ ν φ
  exact ⟨ψ,hψ,fun y hy ↦ normalized_restriction hp κ η ν U hU hψ ⟨y,hy⟩⟩

end BMSZ.Theory.WavefrontRow.Incidence.Germs
