import CombUnipotent.Analysis.OpenCellCompactWalRestriction

/-! # The parabolic determinant on a minimal Iwasawa factor -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Compact.Wallach
open MeasureTheory Filter Topology Real RootDensity ClassicalSpace Polar Polar.Lie
open BMSZ.Analysis.Positive.ClassicalRoots
open scoped Classical Matrix Matrix.Norms.Operator

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {R : Signature}
  {G : Type*} [Group G] [TopologicalSpace G] (M : C.MatrixModel G)
  (H : Seed C R) (hn : M.Native)

variable [IsTopologicalGroup G]
local notation "I" => Fin (Module.finrank ℂ V)

theorem compressed_two {ι : Type*} [Fintype ι] [DecidableEq ι] (x y : ι → ℝ) :
    compress (axial x) (selection y) =
      (Real.exp (∑ i, if 0 < y i then x i else 0) : ℂ) := by
  rw [compress,← det_axial (fun i ↦ if 0 < y i then x i else 0)]
  congr 1
  unfold axial
  rw [diagonal_mul]
  unfold diagonal
  rw [← Matrix.diagonal_one,Matrix.diagonal_sub,Matrix.diagonal_add]
  congr 1
  funext i
  by_cases h : 0 < y i <;> simp [selection,h]

omit [FiniteDimensional ℂ V] [IsTopologicalGroup G] in
theorem positive_sum (t : Coord R.rank) :
    (∑ i, if 0 < test H i then signs H t i else 0) = R.kind.mult * ∑ i, t i := by
  unfold test signs
  erw [H.spectrum.enum.sum_comp (fun j ↦ if 0 < Weights.axis (fun _ ↦ 1) j
    then Weights.axis t j else 0)]
  norm_num [Fintype.sum_sum_type,Fintype.sum_prod_type,Weights.axis,Weights.pm,
    R.copies_eq,Finset.mul_sum]

theorem character (b : (Native.axis M H hn).B) :
    LinearMap.det ((op M b).restrict (preserve M H hn b)) =
      (exp (R.kind.mult * ∑ i, (Native.axis M H hn).H b i) : ℂ) := by
  rw [block_det,compressed M H hn,compressed_two,positive_sum]

end BMSZ.Analysis.OpenCell.Compact.Wallach
