import CombUnipotent.Theory.WavefrontExponentialVelocity

/-! # Continuous weights of matrix conjugation parameters -/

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

def conjugationParam (x : E) : Chart V := groupConj (g x) (chart X)

def conjugationGram (x : E) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ tracePhase (rightVelocity g x (b i))
    (fderiv ℝ (conjugationParam g X) x (b j))

def conjugationWeight (x : E) : ℝ :=
  Real.sqrt |(conjugationGram b g X x).det| / (2 * Real.pi) ^ (Fintype.card ι / 2)

variable {g} (hg : ContDiff ℝ 1 (fun t ↦ groupMatrix (g t)))

include hg

theorem conjugationParam_smooth : ContDiff ℝ 1 (conjugationParam g X) :=
  groupConj_contDiff hg _

omit [Fintype ι] [DecidableEq ι] in
theorem conjugationGram_continuous : Continuous (conjugationGram b g X) := by
  have hd := (conjugationParam_smooth X hg).continuous_fderiv one_ne_zero
  have he : Continuous (fun t : Chart V ↦ (tracePhase t).toContinuousLinearMap) :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp tracePhase).continuous_of_finiteDimensional
  refine continuous_matrix fun i j ↦ ?_
  exact (he.comp (rightVelocity_continuous hg (b i))).clm_apply
    (hd.clm_apply (continuous_const (y := b j)))

theorem conjugationWeight_continuous : Continuous (conjugationWeight b g X) :=
  (conjugationGram_continuous b X hg).matrix_det.abs.sqrt.div_const _

end BMSZ.Theory.WavefrontRow.Incidence.Germs
