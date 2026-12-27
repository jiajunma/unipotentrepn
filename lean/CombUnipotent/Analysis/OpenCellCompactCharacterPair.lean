import CombUnipotent.Analysis.OpenCellCompactSiegelTheorem

/-! # The trace form on the Levi commutant -/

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

def eye : D.levi := ⟨1,fun _ ↦ by rw [one_mul,mul_one]⟩

theorem left_eye (A : D.levi) : D.left A D.eye = A := Subtype.ext (mul_one _)
theorem right_eye (A : D.levi) : D.right A D.eye = A := Subtype.ext (one_mul _)
theorem eye_left (A : D.levi) : D.left D.eye A = A := Subtype.ext (one_mul _)
theorem eye_right (A : D.levi) : D.right D.eye A = A := Subtype.ext (mul_one _)

theorem left_right (A X : D.levi) : D.left A X = D.right X A := rfl

theorem cross (A X : D.levi) : D.left A (D.right A X) = D.right A (D.left A X) :=
  Subtype.ext (mul_assoc _ _ _).symm

/-- The centre is real scalar. This is satisfied by the full real and
quaternionic endomorphism algebras. -/
def Central : Prop := ∀ Z : D.levi, (∀ A, D.left Z A = D.right Z A) → ∃ c : ℝ, Z = c • D.eye

def tr (X : (U →L[ℝ] U)) : ℝ := LinearMap.trace ℝ U X.toLinearMap

def traces : D.levi →ₗ[ℝ] D.levi →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun X Y ↦ tr (X.val * Y.val))
    (by intro x y z; simp [Submodule.coe_add,add_mul,tr])
    (by intro c x y; simp [tr])
    (by intro x y z; simp [Submodule.coe_add,mul_add,tr])
    (by intro c x y; simp [tr])

omit [FiniteDimensional ℝ U] in
theorem tr_cycle (X Y : (U →L[ℝ] U)) : tr (X*Y) = tr (Y*X) :=
  LinearMap.trace_mul_comm ℝ X.toLinearMap Y.toLinearMap

theorem tr_nonneg (X : (U →L[ℝ] U)) :
    tr (adjoint X*X) = ∑ i, ‖X (stdOrthonormalBasis ℝ U i)‖^2 := by
  let e := stdOrthonormalBasis ℝ U
  rw [tr,LinearMap.trace_eq_matrix_trace ℝ e.toBasis]
  apply Fintype.sum_congr
  intro i
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply,e.coe_toBasis,e.coe_toBasis_repr_apply,
    e.repr_apply_apply]
  exact (adjoint_inner_right X _ _).trans (real_inner_self_eq_norm_sq _)

end Datum
end Siegel
end Compact
end BMSZ.Analysis.OpenCell
