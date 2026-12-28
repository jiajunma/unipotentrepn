import CombUnipotent.Theory.WavefrontLocalKCriterion

/-! # A smooth equation in ambient matrices and flag parameters -/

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

def flagEquation (k : realRadical C P → C.compactGroup)
    (p : Chart V × realRadical C P) : realRadical C P :=
  flagProjection hp
    (matrixMul (adjointMatrix C p.1) (compactMatrix (k p.2)) -
      matrixMul (compactMatrix (k p.2)⁻¹) p.1)

theorem flagEquation_compact (g : C.compactGroup) (z : realRadical C P) :
    flagEquation hp k (compactMatrix g,z) = skewProjection hp (g⁻¹ * k z) := by
  rw [flagEquation,skewProjection,compactMatrix_mul,mul_inv_rev,inv_inv,
    compactMatrix_mul,compactMatrix_inv g]

include hg in
theorem flagEquation_smooth : ContDiff ℝ 1 (flagEquation hp k) := by
  have hi : ContDiff ℝ 1 (fun t ↦ compactMatrix (k t)⁻¹) :=
    groupInverse_contDiff (g := fun t ↦ asRealK (k t)) hg
  let L := LinearMap.toContinuousLinearMap ((adjointMatrix C).restrictScalars ℝ)
  exact (flagProjection hp).contDiff.comp
    ((matrixMul_contDiff (L.contDiff.comp contDiff_fst) (hg.comp contDiff_snd)).sub
      (matrixMul_contDiff (hi.comp contDiff_snd) contDiff_fst))

include h₀ in
theorem flagEquation_zero :
    flagEquation hp k (compactMatrix (1 : C.compactGroup),0) = 0 := by
  rw [flagEquation_compact,h₀,inv_one,one_mul,skewProjection,inv_one,sub_self,map_zero]

include hg h₀ hd in
theorem flagEquation_deriv (v : realRadical C P) :
    fderiv ℝ (fun z ↦ flagEquation hp k (compactMatrix (1 : C.compactGroup),z)) 0 v =
      (2 : ℝ) • v := by
  simp only [flagEquation_compact,inv_one,one_mul,skewProjection]
  let g (t : realRadical C P) := asRealK (k t)
  have he : g 0 = 1 := by simp only [g,h₀,map_one]
  have hr : ContDiff ℝ 1 (fun t ↦ groupMatrix (g t)) := hg
  have hi := (groupInverse_contDiff hr).differentiable one_ne_zero 0
  have h := (flagProjection hp).hasFDerivAt.comp 0
    ((hr.differentiable one_ne_zero 0).hasFDerivAt.sub hi.hasFDerivAt)
  change fderiv ℝ ((flagProjection hp) ∘
    ((fun z ↦ groupMatrix (g z)) - (fun z ↦ groupMatrix (g z)⁻¹))) 0 v = _
  rw [h.fderiv,ContinuousLinearMap.comp_apply]
  change flagProjection hp (fderiv ℝ (fun z ↦ groupMatrix (g z)) 0 v -
    fderiv ℝ (fun z ↦ groupMatrix (g z)⁻¹) 0 v) = _
  rw [groupInverse_at_one hr he,sub_neg_eq_add,map_add]
  change flagProjection hp (fderiv ℝ (fun z ↦ compactMatrix (k z)) 0 v) +
    flagProjection hp (fderiv ℝ (fun z ↦ compactMatrix (k z)) 0 v) = _
  rw [hd,flagProjection_lift,two_smul]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
