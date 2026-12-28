import CombUnipotent.Theory.WavefrontKKSArea

/-! # Two orbital densities on a common domain -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem ParamDensity.ratio {b : Basis ι ℝ E} {d : Basis κ ℝ F}
    {φ : E → Chart V} {ψ : F → Chart V} {r : E → F} {x : E} {w v : ℝ}
    (hφ : ParamDensity C b φ x w) (hψ : ParamDensity C d ψ (r x) v)
    {L : E ≃L[ℝ] F} {e : ι ≃ κ} (hl : ∀ i, L (b i) = d (e i))
    (he : φ =ᶠ[𝓝 x] ψ ∘ r) (hr : DifferentiableAt ℝ r x) :
    w = v * |LinearMap.det (fderiv ℝ (L.symm ∘ r) x).toLinearMap| := by
  let t := L.symm ∘ r
  have ht : DifferentiableAt ℝ t x := L.symm.differentiableAt.comp x hr
  have hx : L (t x) = r x := L.apply_symm_apply _
  have hd : DifferentiableAt ℝ ψ (L (t x)) := hx.symm ▸ hψ.1
  have h : φ =ᶠ[𝓝 x] (ψ ∘ L) ∘ t := by
    refine he.trans (EventuallyEq.of_eq ?_)
    ext1 y
    exact congrArg ψ (L.apply_symm_apply _).symm
  rw [hφ.gram,kksGram_chain C b h (hd.comp _ L.differentiableAt) ht,
    kksGram_equiv C b d L e hl hd,hx,← hψ.gram]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
