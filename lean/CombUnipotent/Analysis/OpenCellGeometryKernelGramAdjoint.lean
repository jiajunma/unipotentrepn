import CombUnipotent.Analysis.OpenCellGeometryKernelGramAverage

/-! # Linear inversion on the defining real matrix representation -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open Kernel Packing MeasureTheory Filter Topology ContDiff
open scoped Classical InnerProductSpace

namespace Gram
variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [FiniteDimensional ℝ U]

open ContinuousLinearMap

/-- The nonsingular invariant real bilinear form is represented by J
against the auxiliary positive definite metric. -/
def transpose (J : U ≃L[ℝ] U) :
    (U →L[ℝ] U) →L[ℝ] (U →L[ℝ] U) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun T ↦ J.symm.toContinuousLinearMap.comp ((adjoint T).comp J.toContinuousLinearMap)
    map_add' := by
      intro T S
      ext x
      simp [map_add]
    map_smul' := by
      intro c T
      ext x
      simp }

theorem inverse_eq {G : Type*} [Group G] (A : G →* (U →L[ℝ] U)) (J : U ≃L[ℝ] U)
    (h : ∀ g x y, ⟪A g x,J (A g y)⟫_ℝ = ⟪x,J y⟫_ℝ)
    (g) : A g⁻¹ = transpose J (A g) := by
  ext y
  change A g⁻¹ y = J.symm ((adjoint (A g)) (J y))
  apply J.injective
  rw [J.apply_symm_apply]
  apply ext_inner_left ℝ
  intro x
  have he := h g x (A g⁻¹ y)
  have e : A g (A g⁻¹ y) = y := by
    change (A g * A g⁻¹) y = _
    rw [← map_mul,mul_inv_cancel,map_one]
    rfl
  rw [e] at he
  exact he.symm.trans (adjoint_inner_right (A g) x (J y)).symm

variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D] (j : U →ₗᵢ[ℝ] D)

theorem left_inverse (u : U) : adjoint j.toContinuousLinearMap (j u) = u := by
  exact DFunLike.congr_fun j.adjoint_comp_self u

theorem short_adjoint (v : D) : ‖adjoint j.toContinuousLinearMap v‖ ≤ ‖v‖ := by
  refine ((adjoint j.toContinuousLinearMap).le_opNorm v).trans ?_
  rw [adjoint.norm_map]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (j.toContinuousLinearMap.opNorm_le_bound zero_le_one (fun u ↦ by
      rw [one_mul]; exact (j.norm_map u).le))

theorem adjoint_zero {v : D} (h : ∀ u, ⟪v,j u⟫_ℝ = 0) :
    adjoint j.toContinuousLinearMap v = 0 := by
  apply ext_inner_right ℝ
  intro x
  rw [adjoint_inner_left,inner_zero_left]
  exact h x

end Gram
end BMSZ.Analysis.OpenCell.Induction
