import CombUnipotent.Cayley.Triple
import Mathlib.Algebra.Lie.Classical

/-! # The two matrices of (9.2) and the involutions on sl₂ -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

abbrev Sl := ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)

namespace Sl

def mat (a b c : ℂ) : Sl :=
  ⟨!![a,b;c,-a],by change Matrix.trace !![a,b;c,-a] = 0; simp [Matrix.trace_fin_two]⟩

def H := mat 1 0 0
def E := mat 0 1 0
def F := mat 0 0 1
def X := mat 1 I I
def e := mat 0 I 0

theorem diag (x : Sl) : x.val 1 1 = -x.val 0 0 := by
  have h : Matrix.trace x.val = 0 := x.prop
  rw [Matrix.trace_fin_two] at h
  exact eq_neg_of_add_eq_zero_right h

theorem ext3 {x y : Sl} (a : x.val 0 0 = y.val 0 0) (b : x.val 0 1 = y.val 0 1)
    (c : x.val 1 0 = y.val 1 0) : x = y := by
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact a
  · exact b
  · exact c
  · exact (diag x).trans ((congrArg Neg.neg a).trans (diag y).symm)

theorem entries (x : Sl) : mat (x.val 0 0) (x.val 0 1) (x.val 1 0) = x := ext3 rfl rfl rfl

theorem expansion (a b c : ℂ) : mat a b c = a • H + b • E + c • F := by
  apply ext3 <;> simp [mat,H,E,F]

theorem bracket (a b c r s t : ℂ) :
    ⁅mat a b c,mat r s t⁆ =
      mat (b*t - c*s) (2*(a*s - b*r)) (2*(c*r - a*t)) := by
  apply ext3 <;>
    rw [LieAlgebra.SpecialLinear.sl_bracket] <;> simp [mat] <;> ring

theorem ef : ⁅E,F⁆ = H := by simp [H,E,F,bracket]

theorem he : ⁅H,E⁆ = (2:ℂ) • E := by
  unfold H E
  rw [bracket]
  apply ext3 <;> simp [mat]

theorem hf : ⁅H,F⁆ = -(2:ℂ) • F := by
  unfold H F
  rw [bracket]
  apply ext3 <;> simp [mat]

def bar (x : Sl) := mat (conj (x.val 0 0)) (conj (x.val 0 1)) (conj (x.val 1 0))
def theta (x : Sl) := mat (-x.val 0 0) (-x.val 1 0) (-x.val 0 1)

theorem bar_eq (x : Sl) : (bar x).val = x.val.map (starRingEnd ℂ) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [bar,mat,diag]

theorem theta_eq (x : Sl) : (theta x).val = -x.val.transpose := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [theta,mat,diag]

end Sl

end BMSZ.Cayley
