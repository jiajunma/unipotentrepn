import CombUnipotent.Analysis.OpenCellCompactSiegelMultiplication

/-! # Continuity of the restricted matrix actions -/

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

variable {X : Type*} [TopologicalSpace X]
theorem continuous_action (L : Submodule ℝ (U →L[ℝ] U))
    {F : X → L →L[ℝ] L} {A : X → (U →L[ℝ] U) →L[ℝ] (U →L[ℝ] U)}
    (ha : Continuous A) (h : ∀ x y, (F x y).val = A x y.val) : Continuous F := by
  let M := ContinuousLinearMap.compL ℝ L L (U →L[ℝ] U) L.subtypeL
  have hi : Function.Injective M.toLinearMap := by
    intro f g he
    apply ContinuousLinearMap.ext
    intro x
    exact Subtype.ext (DFunLike.congr_fun (show M f = M g from he) x)
  have he := LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hi)
  rw [he.isEmbedding.continuous_iff]
  have hc : M.toLinearMap ∘ F = fun x ↦ (A x).comp L.subtypeL := by
    funext x
    exact ContinuousLinearMap.ext fun y ↦ h x y
  change Continuous (M.toLinearMap ∘ F)
  rw [hc]
  let B : ((U →L[ℝ] U) →L[ℝ] (U →L[ℝ] U)) →ₗ[ℝ] (L →L[ℝ] (U →L[ℝ] U)) :=
    { toFun T := T.comp L.subtypeL
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hB := LinearMap.continuous_of_finiteDimensional (𝕜 := ℝ)
    (E := ((U →L[ℝ] U) →L[ℝ] (U →L[ℝ] U))) (F' := (L →L[ℝ] (U →L[ℝ] U))) B
  exact hB.comp ha

theorem left_continuous : Continuous D.left := by
  apply continuous_action D.levi
    ((ContinuousLinearMap.mul ℝ (U →L[ℝ] U)).continuous.comp continuous_subtypeVal)
  exact fun _ _ ↦ rfl

theorem change_continuous : Continuous D.change := by
  have hr : Continuous (fun A : D.levi ↦ (ContinuousLinearMap.mul ℝ (U →L[ℝ] U)).flip (adjoint A.val)) :=
    (ContinuousLinearMap.mul ℝ (U →L[ℝ] U)).flip.continuous.comp
      (adjoint.continuous.comp continuous_subtypeVal)
  have hl : Continuous (fun A : D.levi ↦ (ContinuousLinearMap.mul ℝ (U →L[ℝ] U)) A.val) :=
    (ContinuousLinearMap.mul ℝ (U →L[ℝ] U)).continuous.comp continuous_subtypeVal
  exact continuous_action D.rad (hr.clm_comp hl) (fun _ _ ↦ rfl)

end Datum
end Siegel
end Compact
end BMSZ.Analysis.OpenCell
