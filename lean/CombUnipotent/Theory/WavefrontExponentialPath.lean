import CombUnipotent.Theory.WavefrontSecantParameter
import CombUnipotent.Analysis.CartanLieMatrix

/-! # A real matrix exponential with prescribed derivative at zero -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {g : E → C.realGroup}

attribute [local instance] groupTopology

open Analysis.Polar.Lie NormedSpace

variable [FiniteDimensional ℝ E]

theorem real_path_of_algebra {B : Type} [NormedRing B] [NormedAlgebra ℝ B]
    [FiniteDimensional ℝ B] (L : Module.End ℂ V ≃ₐ[ℝ] B) (A : E →ₗ[ℝ] realLie C) :
    ∃ g : E → C.realGroup, g 0 = 1 ∧ ContDiff ℝ 1 (fun t ↦ groupMatrix (g t)) ∧
      ∀ v, fderiv ℝ (fun t ↦ groupMatrix (g t)) 0 v = (A v).val := by
  let W := ((chart.symm.restrictScalars ℝ).trans L.toLinearEquiv).toContinuousLinearEquiv
  let d := W.toContinuousLinearMap.comp
    (LinearMap.toContinuousLinearMap ((realLie C).subtype.comp A))
  have ha (x : E) : chart.symm (A x).val ∈ Analysis.Polar.Lie.real C :=
    ⟨(A x).prop.skew,(A x).prop.real⟩
  let g : E → C.realGroup := fun t ↦ ⟨_,ex_real L (ha t)⟩
  have he : (fun t ↦ groupMatrix (g t)) = W.symm ∘ exp ∘ d := rfl
  refine ⟨g,?_,?_,?_⟩
  · apply (group_embedding C).injective
    change chart (ex L (chart.symm (A 0).val)) = chart (1 : Module.End ℂ V)
    rw [ex,map_zero,Submodule.coe_zero,map_zero,map_zero,exp_zero,map_one]
  · rw [he]
    exact W.symm.contDiff.comp (Analysis.Polar.Tangent.smooth_exp.comp d.contDiff)
  intro v
  have h : HasFDerivAt exp (1 : B →L[ℝ] B) (d 0) := by
    rw [map_zero]
    exact hasFDerivAt_exp_zero
  rw [he,(W.symm.hasFDerivAt.comp 0 (h.comp 0 d.hasFDerivAt)).fderiv]
  exact W.symm_apply_apply _

open scoped Matrix.Norms.Operator in
theorem real_path (A : E →ₗ[ℝ] realLie C) :
    ∃ g : E → C.realGroup, g 0 = 1 ∧ ContDiff ℝ 1 (fun t ↦ groupMatrix (g t)) ∧
      ∀ v, fderiv ℝ (fun t ↦ groupMatrix (g t)) 0 v = (A v).val :=
  real_path_of_algebra (matrices C) A

end BMSZ.Theory.WavefrontRow.Incidence.Germs
