import CombUnipotent.Analysis.OpenCellCompactCharacterAnalytic

/-! # Analyticity and multiplication for the determinant on the radical -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
namespace Siegel
open ContinuousLinearMap
variable {U I : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
namespace Datum
variable (D : Datum I U)

theorem analytic_change (x : D.levi) : AnalyticAt ℝ (fun A ↦ (D.change A).det) x := by
  refine analytic_det (X := D.levi) (V := D.rad) D.change x ?_
  intro Y
  obtain ⟨r,hr⟩ := LinearMap.exists_leftInverse_of_injective D.rad.subtype
    (LinearMap.ker_eq_bot.mpr D.rad.subtype_injective)
  have hr' (Z : D.rad) : r Z.val = Z := LinearMap.congr_fun hr Z
  let l : D.levi →L[ℝ] (U →L[ℝ] U) := D.levi.subtypeL
  let g : D.levi →L[ℝ] (U →L[ℝ] U) := ⟨⟨⟨fun X ↦ adjoint X.val,
      fun X Z ↦ map_add adjoint X.val Z.val⟩,fun c X ↦ map_smul adjoint c X.val⟩,
      adjoint.continuous.comp continuous_subtypeVal⟩
  have hl : AnalyticAt ℝ l x :=
    ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := D.levi) (F := (U →L[ℝ] U)) l x
  have hg : AnalyticAt ℝ g x :=
    ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := D.levi) (F := (U →L[ℝ] U)) g x
  have hc : AnalyticAt ℝ (fun _ : D.levi ↦ Y.val) x := analyticAt_const
  have hn : AnalyticAt ℝ (fun X : D.levi ↦ X.val * Y.val * adjoint X.val) x :=
    (hl.mul hc).mul hg
  have e : (fun A ↦ D.change A Y) =
      r.toContinuousLinearMap ∘ (fun X : D.levi ↦ X.val * Y.val * adjoint X.val) :=
    funext fun X ↦ (hr' (D.change X Y)).symm
  rw [e]
  exact (ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := (U →L[ℝ] U)) (F := D.rad)
    r.toContinuousLinearMap _).comp hn

theorem change_mul (A X : D.levi) :
    D.change (D.left A X) = (D.change A).comp (D.change X) := by
  apply ContinuousLinearMap.ext
  intro Y
  apply Subtype.ext
  rw [change_val,left_val,comp_apply,change_val,change_val,adj_mul]
  simp only [mul_assoc]

theorem change_scalar (t : ℝ) :
    D.change (t • D.eye) = (t^2) • (1 : D.rad →L[ℝ] D.rad) := by
  apply ContinuousLinearMap.ext
  intro Y
  apply Subtype.ext
  rw [change_val,Submodule.coe_smul_of_tower]
  change (t • (1:(U →L[ℝ] U)))*Y.val*adjoint (t • (1:(U →L[ℝ] U))) = t^2 • Y.val
  rw [map_smul,adjoint_one,smul_mul_assoc,one_mul,mul_smul_comm,mul_one,sq,mul_smul]

end Datum
end Siegel
end Compact
end BMSZ.Analysis.OpenCell
