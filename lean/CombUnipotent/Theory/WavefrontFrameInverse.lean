import CombUnipotent.Theory.WavefrontFrameProduct

/-! # Differentiating the inverse of a compact representative -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

theorem adjointMatrix_value (C : ClassicalSpace V) (T : Module.End ℂ V) :
    adjointMatrix C (chart T) = chart (C.bilAdjoint C T) := by
  change chart (C.bilAdjoint C (chart.symm (chart T))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem adjointMatrix_velocity (k : C.compactGroup) (a : realLie C) :
    adjointMatrix C (matrixMul (compactMatrix k) a.val) =
      -matrixMul a.val (compactMatrix k⁻¹) := by
  obtain ⟨A,ha⟩ := chart.surjective a.val
  have hA : A ∈ C.g := by
    have h := a.prop.skew
    rwa [← ha,LinearEquiv.symm_apply_apply] at h
  rw [← ha,compactMatrix,compactMatrix,matrixMul_apply,matrixMul_apply,
    adjointMatrix_value,← map_neg]
  apply congrArg chart
  symm
  apply C.bilAdjoint_unique
  intro x y
  have he := k.prop.1.1 (A x) (k.val.symm y)
  rw [LinearEquiv.apply_symm_apply] at he
  rw [LinearMap.neg_apply,mul_apply_eq_comp,mul_apply_eq_comp,map_neg]
  exact he.trans (eq_neg_of_add_eq_zero_left (hA x (k.val.symm y)))

theorem compactInverse_diff {k : E → C.compactGroup}
    (hk : DifferentiableAt ℝ (fun t ↦ compactMatrix (k t)) x) :
    DifferentiableAt ℝ (fun t ↦ compactMatrix (k t)⁻¹) x := by
  simp only [compactMatrix_inv]
  exact (LinearMap.toContinuousLinearMap ((adjointMatrix C).restrictScalars ℝ)).differentiableAt.comp x hk

theorem compactInverse_deriv {k : E → C.compactGroup}
    (hk : DifferentiableAt ℝ (fun t ↦ compactMatrix (k t)) x) (v : E) (a : realLie C)
    (ha : fderiv ℝ (fun t ↦ compactMatrix (k t)) x v = matrixMul (compactMatrix (k x)) a.val) :
    fderiv ℝ (fun t ↦ compactMatrix (k t)⁻¹) x v = -matrixMul a.val (compactMatrix (k x)⁻¹) := by
  let L := LinearMap.toContinuousLinearMap ((adjointMatrix C).restrictScalars ℝ)
  have he : (fun t ↦ compactMatrix (k t)⁻¹) = L ∘ (fun t ↦ compactMatrix (k t)) :=
    funext fun _ ↦ compactMatrix_inv _
  rw [he,fderiv_comp x L.differentiableAt hk,L.fderiv,ContinuousLinearMap.comp_apply,ha]
  exact adjointMatrix_velocity (k x) a

end BMSZ.Theory.WavefrontRow.Incidence.Germs
