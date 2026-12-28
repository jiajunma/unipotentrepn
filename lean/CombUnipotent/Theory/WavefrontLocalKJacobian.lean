import CombUnipotent.Theory.WavefrontLocalKVelocity

/-! # The compact section Jacobian is nonzero near the origin -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel flagTopology

variable (hp : Isotropic C P)
  {k : realRadical C P → C.compactGroup}
  (hg : ContDiff ℝ 1 (fun t ↦ compactMatrix (k t)))
  (h₀ : k 0 = 1)
  (hd : ∀ v, fderiv ℝ (fun t ↦ compactMatrix (k t)) 0 v = compactLift C P v)

def projectedVelocity (k : realRadical C P → C.compactGroup) (x : realRadical C P) :
    realRadical C P →L[ℝ] realRadical C P :=
  (flagProjection hp).comp (compactDifferential k x)

def projectedDet (k : realRadical C P → C.compactGroup) (x : realRadical C P) : ℝ :=
  LinearMap.det (projectedVelocity hp k x).toLinearMap

include hg in
theorem projectedDet_continuous : Continuous (projectedDet hp k) := by
  have h : Continuous (projectedVelocity hp k) :=
    continuous_const.clm_comp (compactDifferential_continuous hg)
  exact ContinuousLinearMap.continuous_det.comp h

include h₀ hd in
theorem projectedVelocity_zero :
    (projectedVelocity hp k 0).toLinearMap = LinearMap.id := by
  ext1 v
  change flagProjection hp (matrixMul (compactMatrix (k 0)⁻¹)
    (fderiv ℝ (fun t ↦ compactMatrix (k t)) 0 v)) = v
  rw [h₀,inv_one,hd]
  exact (congrArg (flagProjection hp) (groupMatrix_one_mul C _)).trans (flagProjection_lift hp v)

include h₀ hd in
theorem projectedDet_zero : projectedDet hp k 0 = 1 := by
  rw [projectedDet,projectedVelocity_zero hp h₀ hd,LinearMap.det_id]

include hg h₀ hd in
theorem projectedDet_near : ∀ᶠ x in 𝓝 0, projectedDet hp k x ≠ 0 :=
  (projectedDet_continuous hp hg).continuousAt.eventually_ne
    ((projectedDet_zero hp h₀ hd).trans_ne one_ne_zero)

end BMSZ.Theory.WavefrontRow.Incidence.Germs
