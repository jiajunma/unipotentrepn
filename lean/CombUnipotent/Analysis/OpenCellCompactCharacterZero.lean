import CombUnipotent.Analysis.OpenCellCompactCharacterDerivative

/-! # Characters trivial on homotheties are locally constant -/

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
variable {R : D.levi → ℝ} (hm : ∀ X Y, R (D.left X Y) = R X * R Y)
  (hd : DifferentiableAt ℝ R D.eye)

theorem deriv_scalar (hs : ∀ᶠ t : ℝ in 𝓝 1, R (t • D.eye) = 1)
    (hd : DifferentiableAt ℝ R D.eye) :
    fderiv ℝ R D.eye D.eye = 0 := by
  let L := toSpanSingleton ℝ D.eye
  have h : HasFDerivAt R (fderiv ℝ R D.eye) (L 1) := by simpa [L] using hd.hasFDerivAt
  have he := h.comp 1 L.hasFDerivAt
  have hz : R ∘ L =ᶠ[𝓝 1] fun _ ↦ (1:ℝ) := hs
  have he' := (he.congr_of_eventuallyEq hz.symm).unique (hasFDerivAt_const (1:ℝ) (1:ℝ) (𝕜 := ℝ))
  have := DFunLike.congr_fun he' 1
  simpa [L] using this

theorem left_onto (A : D.levi) (hu : IsUnit A.val) : Function.Surjective (D.left A) := by
  let C : D.levi := ⟨_,D.inv_mem A.val (Ring.inverse A.val) A.prop
    (Ring.mul_inverse_cancel _ hu) (Ring.inverse_mul_cancel _ hu)⟩
  intro X
  refine ⟨D.left C X,Subtype.ext ?_⟩
  rw [left_val,left_val,← mul_assoc]
  change A.val * Ring.inverse A.val * X.val = X.val
  rw [Ring.mul_inverse_cancel _ hu,one_mul]

include hm hd

theorem deriv_zero (hc : D.Central)
    (hs : ∀ᶠ t : ℝ in 𝓝 1, R (t • D.eye) = 1)
    (he : ∀ᶠ A in 𝓝 D.eye, R A ≠ 0 ∧ DifferentiableAt ℝ R A) :
    ∀ᶠ A in 𝓝 D.eye, fderiv ℝ R A = 0 := by
  have h₀ := D.cyclic_zero hc (fderiv ℝ R D.eye).toLinearMap
    (D.deriv_scalar hs hd) (D.deriv_cyclic hm hd he)
  have hu : ∀ᶠ A in 𝓝 D.eye, IsUnit A.val :=
    (Units.isOpen.preimage continuous_subtypeVal).mem_nhds
      (show IsUnit D.eye.val from isUnit_one)
  filter_upwards [he,hu] with A ha hA
  apply ContinuousLinearMap.ext
  intro X
  obtain ⟨Y,rfl⟩ := D.left_onto A hA X
  rw [D.deriv_left hm hd A ha.2]
  have hz : fderiv ℝ R D.eye Y = 0 := LinearMap.congr_fun h₀ Y
  rw [hz,mul_zero,zero_apply]

end Datum
end Siegel
end Compact
end BMSZ.Analysis.OpenCell
