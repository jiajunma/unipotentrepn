import CombUnipotent.Theory.WavefrontFourierExchange
import CombUnipotent.Theory.WavefrontFourierCovariance

/-! # Absolute integration of all three Levi, compact and radical variables -/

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

def fullSlice (φ : 𝓢(Chart V,ℂ)) (p : realBlocks hp × C.compactGroup × realRadical C P) : ℂ :=
  φ (act p.1.val (productVariables C P p.2))

theorem fullSlice_continuous (φ : 𝓢(Chart V,ℂ)) : Continuous (fullSlice hp φ) := by
  let a := fun p : realBlocks hp × C.compactGroup × realRadical C P ↦ leviConj hp p.2.1
  have ha : Continuous a := (leviConj_continuous hp).comp (continuous_fst.comp continuous_snd)
  have hb := (strictConj_continuous (C := C) (P := P)).comp
    (continuous_snd (X := realBlocks hp))
  have h := φ.continuous.comp ((ha.clm_apply continuous_fst).add hb)
  simpa only [a,Function.comp_def,Pi.add_apply,slice_add] using! h

theorem fullSlice_integrable (φ : 𝓢(Chart V,ℂ)) (x : realBlocks hp) :
    Integrable (fun p ↦ fullSlice hp φ p * phase (leviPhase hp p.1 x))
      (η.prod (κ.prod ν)) := by
  have h : Integrable (fullSlice hp φ) (η.prod (κ.prod ν)) :=
    (slice_uniform hp κ ν φ).joint η (fullSlice_continuous hp φ).aestronglyMeasurable
  exact integrable_phase h
    (((leviPhase hp).flip x).continuous_of_finiteDimensional.measurable.comp measurable_fst)

end BMSZ.Theory.WavefrontRow.Incidence.Germs
