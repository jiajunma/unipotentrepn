import CombUnipotent.Analysis.OpenCellCompactWalRate

/-! # Compressing a matrix along a coordinate selector -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Compact.Wallach
open MeasureTheory Filter Topology Real
open scoped Classical Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ

def selection (x : ι → ℝ) (i : ι) : ℝ := if 0 < x i then 1 else 0

def diagonal (x : ι → ℝ) : M := Matrix.diagonal (fun i ↦ (x i : ℂ))

def axial (x : ι → ℝ) : M := diagonal (Real.exp ∘ x)

def compress (A : M) (u : ι → ℝ) : ℂ := (1 - diagonal u + A * diagonal u).det

theorem diagonal_mul (x y : ι → ℝ) : diagonal x * diagonal y = diagonal (x*y) := by
  simp [diagonal,Matrix.diagonal_mul_diagonal]

theorem det_axial (x : ι → ℝ) : (axial x).det = (Real.exp (∑ i, x i) : ℂ) := by
  simp only [axial,diagonal,Matrix.det_diagonal,Function.comp_apply,Real.exp_sum,
    Complex.ofReal_prod]

def upside (x : ι → ℝ) (i) := max (x i) 0

theorem selected (x : ι → ℝ) :
    1 - diagonal (selection x) + axial x * diagonal (selection x) = axial (upside x) := by
  unfold axial
  rw [diagonal_mul]
  unfold diagonal
  rw [← Matrix.diagonal_one,Matrix.diagonal_sub,Matrix.diagonal_add]
  congr 1
  funext i
  by_cases h : 0 < x i
  · simp [selection,upside,h,max_eq_left h.le]
  · simp [selection,upside,h,max_eq_right (le_of_not_gt h)]

theorem det_compress (x : ι → ℝ) :
    compress (axial x) (selection x) = (Real.exp (∑ i, upside x i) : ℂ) := by
  rw [compress,selected,det_axial]

omit [Fintype ι] in
theorem diagonal_continuous : Continuous (diagonal (ι := ι)) := by
  unfold diagonal
  fun_prop

end BMSZ.Analysis.OpenCell.Compact.Wallach
