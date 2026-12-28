import CombUnipotent.Theory.WavefrontBoundaryCorrect

/-! # A parameter Jacobian from the ambient differential -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

variable {ι : Type} [Fintype ι] [DecidableEq ι] {t : ℝ}

theorem ParamDensity.correct {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E} {b : Basis ι ℝ E} {φ : E → Chart V} {w : ℝ}
    (h : ParamDensity C b φ u w) {f : Chart V → Chart V}
    (hf : DifferentiableAt ℝ f (φ u)) (g : C.realGroup) (ht : 0 < t)
    {L : Module.End ℝ (Chart V)}
    (hL : ∀ v, L v - v ∈ orbitTangent C (chart.symm (φ u)))
    (he : chart.symm (f (φ u)) = t ^ 2 • g.val.conj (chart.symm (φ u)))
    (hd : ∀ v, fderiv ℝ f (φ u) v = t ^ 2 • adMatrix g (L v)) :
    ParamDensity C b (f ∘ φ) u (t ^ Fintype.card ι * |LinearMap.det L| * w) := by
  obtain ⟨hφ,hr,v,hv,rfl⟩ := h
  refine paramDensity_mk he (hf.comp u hφ) ((scaledAd C _ g ht).finrank_eq.symm.trans hr)
    _ ?_ (frameDensity_correct hr v g ht hL).symm
  intro i
  rw [fderiv_comp _ hf hφ,ContinuousLinearMap.comp_apply,hv,hd]
  rfl

end BMSZ.Theory.WavefrontRow.Incidence.Germs
