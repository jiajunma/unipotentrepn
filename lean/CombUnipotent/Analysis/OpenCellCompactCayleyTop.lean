import CombUnipotent.Analysis.OpenCellCompactCayleyCharacter

/-! # Differentiability along any germ of defining matrices -/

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
namespace Parabolic
variable {D} {P : Type*} [Group P] [TopologicalSpace P] (S : D.Parabolic P)
  (ψ : P →* ℂ) (hk : ∀ g, S.T g = 1 → ψ g = 1)

def readTop (U : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U] :
    ((U × U) →L[ℝ] (U × U)) →L[ℝ] (U →L[ℝ] U) :=
  (compL ℝ U (U × U) U (fst ℝ U U)).comp ((compL ℝ U (U × U) (U × U)).flip (inl ℝ U U))

theorem smooth_det :
    Differentiable ℝ (fun g : U →L[ℝ] U ↦ g.det) := by
  intro x
  apply (analytic_det (fun g : U →L[ℝ] U ↦ g) x ?_).differentiableAt
  intro y
  exact (ContinuousLinearMap.apply ℝ U y).analyticAt x

theorem matrix_derivative (h : D.Central) (hc : Continuous ψ)
    (hk : {x | S.T x = 1}.Finite) {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]
    {u : N → P} (hu : u 0 = 1) (hu' : ContinuousAt u 0)
    (hd : DifferentiableAt ℝ (S.T ∘ u) 0) :
    DifferentiableAt ℝ (ψ ∘ u) 0 := by
  apply S.finite_derivative ψ h hc hk hu hu'
  have hT : DifferentiableAt ℝ (S.top ∘ u) 0 := (readTop U).differentiableAt.comp 0 hd
  have hD : DifferentiableAt ℝ (fun t ↦ (S.top (u t)).det) 0 :=
    (smooth_det _).comp 0 hT
  have he : S.radius ∘ u =
      fun t ↦ Real.log (S.top (u t)).det / Module.finrank ℝ U := by
    funext t
    exact congrArg (fun a : ℝ ↦ a / Module.finrank ℝ U) (Real.log_abs (S.top (u t)).det)
  rw [he]
  simp_rw [div_eq_mul_inv]
  exact (hD.log (S.top_det _)).mul (differentiableAt_const _)
end Parabolic
end Datum
end Siegel
end Compact
end BMSZ.Analysis.OpenCell
