import CombUnipotent.Analysis.OpenCellCompactViewBound

/-! # Two traces on a real matrix algebra -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory Filter Topology
open scoped Classical InnerProductSpace

namespace Compact.Siegel
namespace Radical
open ContinuousLinearMap
variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
local notation "Mat" => (D →L[ℝ] D)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem repr (A : Matrix ι ι ℝ) (i j : ι) :
    (Matrix.stdBasis ℝ ι ι).repr A (i,j) = A i j := by
  let f : Matrix ι ι ℝ →ₗ[ℝ] ℝ :=
    { toFun M := M i j
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  suffices (Matrix.stdBasis ℝ ι ι).coord (i,j) = f from LinearMap.congr_fun this A
  apply (Matrix.stdBasis ℝ ι ι).ext
  rintro ⟨k,l⟩
  simp only [Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply]
  rw [Matrix.stdBasis_eq_single]
  change _ = Matrix.single k l (1:ℝ) i j
  simp [Matrix.single_apply,eq_comm]

theorem entry (A B : Matrix ι ι ℝ) (i j k l : ι) :
    (A * Matrix.single i j (1:ℝ) * B) k l = A k i * B j l := by
  rw [Matrix.mul_assoc,Matrix.mul_apply,Finset.sum_eq_single i]
  · rw [Matrix.single_mul_apply_same,one_mul]
  · intro z _ hz
    rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hz, mul_zero]
  · simp

theorem coord_trace (f : Module.End ℝ (Matrix ι ι ℝ)) :
    LinearMap.trace ℝ _ f = ∑ i, ∑ j, f (Matrix.single i j 1) i j := by
  rw [LinearMap.trace_eq_matrix_trace _ (Matrix.stdBasis ℝ ι ι), Matrix.trace, Fintype.sum_prod_type]
  simp only [Matrix.diag_apply,LinearMap.toMatrix_apply,repr,Matrix.stdBasis_eq_single]

end Radical
end Compact.Siegel
end BMSZ.Analysis.OpenCell
