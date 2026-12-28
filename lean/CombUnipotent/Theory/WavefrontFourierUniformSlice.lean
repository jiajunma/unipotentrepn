import CombUnipotent.Theory.WavefrontFourierRestrict

/-! # Uniform Schwartz estimates in the compact and strict variables -/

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

variable (dk : Measure C.compactGroup) [IsFiniteMeasure dk]
    (dR : Measure (realRadical C P)) [dR.IsAddHaarMeasure]

theorem slice_uniform (φ : 𝓢(Chart V,ℂ)) :
    UniformFamily (dk.prod dR)
      (fun p x ↦ φ (act (x : realBlocks hp).val (productVariables C P p))) := by
  obtain ⟨D,hD,hd⟩ := diagonal_projection hp
  obtain ⟨B,hB,he⟩ := vertical_projection hp
  obtain ⟨M,hM,hm⟩ := leviConj_bound hp
  have ha := affine_uniform φ (fun p : C.compactGroup × realRadical C P ↦ leviConj hp p.1)
    strictConj ((leviConj_continuous hp).comp continuous_fst) strictConj_continuous
    (fun p ↦ 1 + ‖p.2‖) (fun _ ↦ by positivity) (radicalDimension C P + 1)
    ((radial_integrable dR).comp_snd dk) hD.le (B := 1+B) (by positivity) hM
    (by
      intro x p
      rw [slice_add]
      exact (hd _ x.prop _).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left zero_le_one) hD.le))
    (by
      intro x p
      rw [slice_add]
      have h := he _ x.prop (productVariables C P p)
      change ‖chart (chart.symm p.2.val)‖ ≤ _ at h
      rw [LinearEquiv.apply_symm_apply] at h
      change 1 + ‖p.2.val‖ ≤ _
      nlinarith [norm_nonneg (act x.val (productVariables C P p))])
    (fun p ↦ hm p.1)
  change UniformFamily (dk.prod dR)
    (fun p x ↦ φ (leviConj hp p.1 x + strictConj p)) at ha
  simpa only [slice_add] using ha

end BMSZ.Theory.WavefrontRow.Incidence.Germs
