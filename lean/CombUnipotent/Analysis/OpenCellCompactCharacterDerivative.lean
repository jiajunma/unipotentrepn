import CombUnipotent.Analysis.OpenCellCompactCharacterCentral

/-! # Left and right differentiation of a multiplicative function -/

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

theorem const_mul_deriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → ℝ} {x : V} (h : DifferentiableAt ℝ f x) (b : ℝ) :
    HasFDerivAt (fun y ↦ b*f y) (b • fderiv ℝ f x) x :=
  h.hasFDerivAt.const_mul b

include hm hd

theorem deriv_left (A : D.levi) (ha : DifferentiableAt ℝ R A) (X : D.levi) :
    fderiv ℝ R A (D.left A X) = R A * fderiv ℝ R D.eye X := by
  have h : HasFDerivAt R (fderiv ℝ R A) (D.left A D.eye) := by
    rw [D.left_eye]; exact ha.hasFDerivAt
  have hz := h.comp D.eye (D.left A).hasFDerivAt
  rw [show R ∘ D.left A = fun x ↦ R A * R x from funext (hm A)] at hz
  exact DFunLike.congr_fun (hz.unique (const_mul_deriv (V := D.levi) (f := R) (x := D.eye) hd (R A))) X

theorem deriv_right (A : D.levi) (ha : DifferentiableAt ℝ R A) (X : D.levi) :
    fderiv ℝ R A (D.right A X) = R A * fderiv ℝ R D.eye X := by
  have h : HasFDerivAt R (fderiv ℝ R A) (D.right A D.eye) := by
    rw [D.right_eye]; exact ha.hasFDerivAt
  have hz := h.comp D.eye (D.right A).hasFDerivAt
  rw [show R ∘ D.right A = fun x ↦ R A * R x from funext fun x ↦ (hm x A).trans (mul_comm _ _)] at hz
  exact DFunLike.congr_fun (hz.unique (const_mul_deriv (V := D.levi) (f := R) (x := D.eye) hd (R A))) X

theorem deriv_cyclic (he : ∀ᶠ A in 𝓝 D.eye, R A ≠ 0 ∧ DifferentiableAt ℝ R A)
    (A X : D.levi) :
    fderiv ℝ R D.eye (D.left A X) = fderiv ℝ R D.eye (D.right A X) := by
  let L := (fderiv ℝ R D.eye).comp (D.right X)
  let M := (fderiv ℝ R D.eye).comp (D.left X)
  have h : L =ᶠ[𝓝 D.eye] M := by
    filter_upwards [he] with Y hY
    apply mul_left_cancel₀ hY.1
    change R Y * fderiv ℝ R D.eye (D.left Y X) = R Y * fderiv ℝ R D.eye (D.right Y X)
    rw [← D.deriv_right hm hd _ hY.2,← D.deriv_left hm hd _ hY.2,D.cross]
  have heq : L = M := by
    have z := h.fderiv_eq (𝕜 := ℝ)
    rw [L.hasFDerivAt.fderiv,M.hasFDerivAt.fderiv] at z
    exact z
  exact DFunLike.congr_fun heq A

end Datum
end Siegel
end Compact
end BMSZ.Analysis.OpenCell
