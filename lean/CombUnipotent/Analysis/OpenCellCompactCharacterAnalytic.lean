import CombUnipotent.Analysis.OpenCellCompactCharacterIdentity

/-! # Analyticity of the determinant on families of operators -/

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

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem analytic_det (T : X → V →L[ℝ] V) (x : X)
    (h : ∀ y, AnalyticAt ℝ (fun x ↦ T x y) x) :
    AnalyticAt ℝ (fun x ↦ (T x).det) x := by
  let b := Module.finBasis ℝ V
  let m := fun z ↦ LinearMap.toMatrix b b (T z).toLinearMap
  have he (i j) : AnalyticAt ℝ (fun z ↦ m z i j) x := by
    have hz := ((b.coord i).toContinuousLinearMap.analyticAt _).comp (h (b j))
    simp only [m,LinearMap.toMatrix_apply]
    exact hz
  let n := Fin (Module.finrank ℝ V)
  let d (σ : Equiv.Perm n) (z : X) := (Equiv.Perm.sign σ : ℤ) *
    (∏ i, m z (σ i) i)
  have hd (σ : Equiv.Perm n) : AnalyticAt ℝ (d σ) x := by
    have hp := Finset.analyticAt_prod (f := fun i z ↦ m z (σ i) i)
      Finset.univ (fun i _ ↦ he (σ i) i)
    have hc : AnalyticAt ℝ (fun _ : X ↦ ((Equiv.Perm.sign σ : ℤ) : ℝ)) x := analyticAt_const
    simpa only [d,Pi.mul_def,Finset.prod_apply] using hc.mul hp
  have hi : (fun z ↦ (T z).det) = ∑ σ, d σ := by
    funext z
    change LinearMap.det (T z).toLinearMap = _
    rw [← LinearMap.det_toMatrix b,Matrix.det_apply',Finset.sum_apply]
  rw [hi]
  exact Finset.analyticAt_sum _ (fun i _ ↦ hd i)

theorem analytic_scalar (x : D.levi) : AnalyticAt ℝ (fun z : D.levi ↦ z.val.det) x := by
  apply analytic_det (fun z : D.levi ↦ z.val)
  intro y
  let F : D.levi →L[ℝ] U := ((ContinuousLinearMap.apply ℝ U) y).comp D.levi.subtypeL
  exact ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := D.levi) (F := U) F x

end Datum
end Siegel
end Compact
end BMSZ.Analysis.OpenCell
