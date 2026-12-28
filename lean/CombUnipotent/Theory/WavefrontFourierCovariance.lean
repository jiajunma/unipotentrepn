import CombUnipotent.Theory.WavefrontFourierAdjoint

/-! # Covariance of the complex transform for any real Haar measure -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical SchwartzMap ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel

theorem compactConj_phase (k : C.compactGroup) (x y : Chart V) :
    pairing (compactConj k x) (compactConj k y) = pairing x y := by
  refine (pairing_invariant k.val (chart.symm x) (chart.symm y)).trans ?_
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

theorem compactConj_transform (μ : Measure (realLie C)) [μ.IsAddHaarMeasure]
    (φ : 𝓢(Chart V,ℂ)) (k : C.compactGroup) (y : Chart V) :
    complexTransform (realLie C) μ φ (compactConj k y) =
      complexTransform (realLie C) μ
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (compactConj k) φ) y := by
  have e := integral_map_equiv (μ := μ) (realConj k).toHomeomorph.toMeasurableEquiv
    (fun x ↦ φ x.val * phase (pairing x.val (compactConj k y)))
  change (∫ x, φ x.val * phase (pairing x.val (compactConj k y)) ∂μ.map (realConj k)) =
    (∫ x, φ (compactConj k x.val) * phase (pairing (compactConj k x.val) (compactConj k y)) ∂μ) at e
  simp only [realConj_haar,compactConj_phase] at e
  exact e

end BMSZ.Theory.WavefrontRow.Incidence.Germs
