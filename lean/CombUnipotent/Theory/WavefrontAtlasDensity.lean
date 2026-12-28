import CombUnipotent.Theory.WavefrontAtlasTransport

/-! # Invariant frame densities for conjugated parameterizations -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

variable (g : C.realGroup) {ι : Type} [Fintype ι] [DecidableEq ι]

theorem frameDensity_ad (v : ι → orbitTangent C X) :
    frameDensity (fun i ↦ adTransport g X (v i)) = frameDensity v := by
  have h : frameMatrix (fun i ↦ adTransport g X (v i)) = frameMatrix v := by
    ext i j
    exact kirillov_ad g X _ _
  rw [frameDensity,h,← (adTransport g X).finrank_eq,frameDensity]

theorem ParamDensity.ad {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {b : Basis ι ℝ E} {φ : E → Chart V} {w : ℝ}
    (h : ParamDensity C b φ x w) : ParamDensity C b (groupConj g ∘ φ) x w := by
  obtain ⟨hd,hr,v,hv,rfl⟩ := h
  have he : chart.symm ((groupConj g ∘ φ) x) = g.val.conj (chart.symm (φ x)) :=
    chart.symm_apply_apply _
  have hf := (adMatrix g).hasFDerivAt.comp x hd.hasFDerivAt
  refine paramDensity_mk he hf.differentiableAt
    ((adTransport g _).finrank_eq.symm.trans hr)
    (fun i ↦ adTransport g _ (v i)) ?_ (frameDensity_ad g v).symm
  intro i
  change fderiv ℝ (adMatrix g ∘ φ) x (b i) = _
  rw [hf.fderiv,ContinuousLinearMap.comp_apply,hv]
  rfl

end BMSZ.Theory.WavefrontRow.Incidence.Germs
