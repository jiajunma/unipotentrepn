import CombUnipotent.Analysis.OpenCellCompactOneParamDerivative

/-! # A continuous direction in the matrix image is exponential -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
namespace OneParam
open NormedSpace
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
  (β : ℝ → R) (hc : Continuous β) (h₀ : β 0 = 1)
  (h : ∀ x y, β (x+y) = β x * β y)

include hc h₀ h in
theorem exponential : ∃ X : R, ∀ t : ℝ, β t = NormedSpace.exp (t • X) := by
  let X := deriv β 0
  have hd (t) : HasDerivAt β (β t * X) t := by
    let L := ContinuousLinearMap.mul ℝ R (β t)
    have hu : HasDerivAt (fun s ↦ s-t) 1 t := (hasDerivAt_id' t).sub_const _
    have hβ : HasDerivAt β X (t-t) := by
      rw [sub_self]
      exact (differentiable β hc h₀ h 0).hasDerivAt
    have ht := hβ.scomp (h := fun s ↦ s-t) t hu
    rw [one_smul] at ht
    have hh := L.hasFDerivAt.comp_hasDerivAt t ht
    have he : L ∘ β ∘ (fun s ↦ s-t) = β := by
      funext s
      change β t * β (s-t) = β s
      rw [← h,add_sub_cancel]
    rwa [he] at hh
  let g := fun t : ℝ ↦ β t * NormedSpace.exp (t • (-X))
  have hg (t) : HasDerivAt g 0 t := by
    let L := ContinuousLinearMap.mul ℝ R
    have h₁ := L.hasFDerivAt.comp_hasDerivAt t (hd t)
    have h₂ := hasDerivAt_exp_smul_const' (-X) t
    have hh := h₁.clm_apply h₂
    change HasDerivAt g (β t*X*NormedSpace.exp (t • (-X)) + β t*(-X*NormedSpace.exp (t • (-X)))) t at hh
    rwa [mul_assoc,neg_mul,mul_neg,add_neg_cancel] at hh
  refine ⟨X,fun t ↦ ?_⟩
  have hh := is_const_of_deriv_eq_zero (f := g) (fun r ↦ (hg r).differentiableAt)
    (fun r ↦ (hg r).deriv) t 0
  have he : NormedSpace.exp (t • (-X)) * NormedSpace.exp (t • X) = 1 := by
    rw [smul_neg,← exp_add_of_commute_of_mem_ball (Commute.refl (t • X)).neg_left
      ((expSeries_radius_eq_top ℝ R).symm ▸ edist_lt_top _ _)
      ((expSeries_radius_eq_top ℝ R).symm ▸ edist_lt_top _ _),neg_add_cancel,exp_zero]
  have hh' := congrArg (fun y ↦ y * NormedSpace.exp (t • X)) hh
  simpa only [g,h₀,zero_smul,exp_zero,mul_assoc,he,mul_one,one_mul] using hh'
end OneParam
end Compact
end BMSZ.Analysis.OpenCell
