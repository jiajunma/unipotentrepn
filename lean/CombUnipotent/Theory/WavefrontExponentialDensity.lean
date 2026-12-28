import CombUnipotent.Theory.WavefrontExponentialWeight

/-! # Actual Kirillov densities of full-rank conjugation parameters -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {g : E → C.realGroup}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E)
    (g : E → C.realGroup) (X : Module.End ℂ V)

variable {g} (hg : ContDiff ℝ 1 (fun t ↦ groupMatrix (g t)))
    (hd : finrank ℝ (orbitTangent C X) = Fintype.card ι)

include hg hd

theorem conjugationParam_density (x : E) :
    ParamDensity C b (conjugationParam g X) x (conjugationWeight b g X x) := by
  have he : chart.symm (conjugationParam g X x) = (g x).val.conj X := by
    rw [conjugationParam,groupConj,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
  have hn : finrank ℝ (orbitTangent C (chart.symm (conjugationParam g X x))) = Fintype.card ι := by
    rw [he]
    exact (adTransport (g x) X).finrank_eq.symm.trans hd
  let v (i : ι) := orbitVector C (chart.symm (conjugationParam g X x))
    ⟨_,rightVelocity_real hg x (b i)⟩
  have hv (i : ι) : fderiv ℝ (conjugationParam g X) x (b i) = (v i).val :=
    groupConj_velocity hg (chart X) x (b i)
  refine ⟨(conjugationParam_smooth X hg).differentiable one_ne_zero x,hn,v,hv,?_⟩
  have hm : conjugationGram b g X x = frameMatrix v := by
    ext i j
    change tracePhase _ (fderiv ℝ (conjugationParam g X) x (b j)) =
      kirillov _ _ (orbitVector _ _ _) (v j)
    rw [hv,kirillov_vector]
  rw [conjugationWeight,frameDensity,hm,hn]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
