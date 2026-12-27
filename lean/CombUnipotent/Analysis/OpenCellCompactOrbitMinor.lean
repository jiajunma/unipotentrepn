import CombUnipotent.Analysis.OpenCellCompactOrbitNull

/-! # Finite right translates of the transverse minor -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
variable {K V U : Type*} [Group K] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ V] [FiniteDimensional ℝ U]
  {I : Type*}

theorem finite_sum (s : Finset I) (f : I → K → ℂ) (h : ∀ i, FiniteKernel (f i)) :
    FiniteKernel (fun k ↦ ∑ i ∈ s, f i k) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Kernels.constant (K := K) 0)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact Kernels.add (h i) ih

theorem finite_prod (s : Finset I) (f : I → K → ℂ) (h : ∀ i, FiniteKernel (f i)) :
    FiniteKernel (fun k ↦ ∏ i ∈ s, f i k) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Kernels.constant (K := K) 1)
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact Kernels.mul (h i) ih

theorem real_entry (T : K →* (V →L[ℝ] V)) (l : V →ₗ[ℝ] ℝ) (x : V) :
    FiniteKernel (fun k ↦ (l (T k x) : ℂ)) := by
  let b := Module.finBasis ℝ V
  let F := fun i k ↦ (l (T k (b i)) : ℂ)
  apply Kernels.of_finite (Submodule.fg_span (Set.finite_range F))
  intro a
  have h : (fun k ↦ (l (T (k*a) x) : ℂ)) = ∑ i, (↑(b.repr (T a x) i) : ℂ) • F i := by
    funext k
    rw [map_mul,ContinuousLinearMap.mul_def,ContinuousLinearMap.comp_apply]
    conv_lhs => rw [← b.sum_repr (T a x)]
    simp only [map_sum,map_smul,smul_eq_mul,Complex.ofReal_sum,Complex.ofReal_mul,
      Finset.sum_apply,Pi.smul_apply,F]
  rw [h]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self _))

theorem finite_det (T : K →* (V →L[ℝ] V)) (l : V →ₗ[ℝ] U) (r : U →ₗ[ℝ] V) :
    FiniteKernel (fun k ↦
      Complex.ofReal (LinearMap.det (l.comp ((T k).toLinearMap.comp r)))) := by
  let b := Module.finBasis ℝ U
  have h (k) := LinearMap.det_toMatrix b (l.comp ((T k).toLinearMap.comp r))
  simp only [← h,Matrix.det_apply',Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_prod]
  apply finite_sum _ _
  intro σ
  apply Kernels.mul (Kernels.constant _)
  apply finite_prod _ _
  intro i
  simp only [LinearMap.toMatrix_apply,LinearMap.comp_apply]
  exact real_entry T ((b.coord (σ i)).comp l) (r (b i))

end Compact
end BMSZ.Analysis.OpenCell
