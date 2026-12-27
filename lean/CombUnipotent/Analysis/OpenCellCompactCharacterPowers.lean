import CombUnipotent.Analysis.OpenCellCompactCharacterRadical

/-! # A dimension formula for the determinant character -/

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

theorem power_identity (hc : D.Central) (A : D.levi) :
    (D.change A).det ^ Module.finrank ℝ U =
      A.val.det ^ (2 * Module.finrank ℝ D.rad) := by
  let n := Module.finrank ℝ U
  let r := Module.finrank ℝ D.rad
  let f (A : D.levi) := (D.change A).det ^ n
  let g (A : D.levi) := A.val.det ^ (2*r)
  have hf : AnalyticOnNhd ℝ f Set.univ := fun X _ ↦ (D.analytic_change X).pow n
  have hg : AnalyticOnNhd ℝ g Set.univ := fun X _ ↦ (D.analytic_scalar X).pow (2*r)
  have fm (X Y : D.levi) : f (D.left X Y) = f X * f Y := by
    unfold f
    rw [D.change_mul,← mul_pow]
    exact congrArg (fun z ↦ z^n)
      (LinearMap.det_comp (D.change X).toLinearMap (D.change Y).toLinearMap)
  have gm (X Y : D.levi) : g (D.left X Y) = g X * g Y := by
    unfold g
    rw [D.left_val,← mul_pow]
    exact congrArg (fun z ↦ z^(2*r)) (LinearMap.det_comp X.val.toLinearMap Y.val.toLinearMap)
  have hs (t : ℝ) : f (t • D.eye) = g (t • D.eye) := by
    unfold f g
    rw [D.change_scalar]
    change LinearMap.det ((t^2) • (LinearMap.id : D.rad →ₗ[ℝ] D.rad)) ^ n =
      LinearMap.det (t • (LinearMap.id : U →ₗ[ℝ] U)) ^ (2*r)
    rw [LinearMap.det_smul,LinearMap.det_smul,LinearMap.det_id,LinearMap.det_id,
      mul_one,mul_one,← pow_mul,← pow_mul,← pow_mul,mul_comm _ n]
    rw [← mul_assoc,mul_comm 2 n,mul_assoc]
  have h₁ : g D.eye = 1 := by
    change LinearMap.det (LinearMap.id : U →ₗ[ℝ] U) ^ (2*r) = 1
    rw [LinearMap.det_id,one_pow]
  exact congrFun (D.character_unique hc f g hf hg fm gm hs h₁) A

end Datum
end Siegel
end Compact
end BMSZ.Analysis.OpenCell
