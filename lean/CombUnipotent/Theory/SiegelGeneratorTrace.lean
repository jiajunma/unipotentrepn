import CombUnipotent.Theory.SiegelGeneratorCommutator

/-! # Differentiating compact matrix entries -/

noncomputable section

namespace BMSZ.Theory.SiegelGenerator
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : Bool}

namespace Form
variable (F : Form ι b)

def coordinate (Z B : Matrix ι ι ℂ) : ℂ := (F.sharp Z * B).trace

theorem tangent {Z : ℝ → Matrix ι ι ℂ} {U : Matrix ι ι ℂ}
    (h : ∀ i j, HasDerivAt (fun t ↦ Z t i j) (U i j) 0) (B) :
    HasDerivAt (fun t ↦ F.coordinate (Z t) B) (F.coordinate U B) 0 := by
  simp only [coordinate,← F.adjoint]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ (h i j).mul_const _

theorem rotation (Z X B : Matrix ι ι ℂ) (h : F.sharp X = -X) :
    F.coordinate (Z*X) B = - F.coordinate Z (B*X) := by
  rw [coordinate,coordinate,F.reverse,h,neg_mul,neg_mul,Matrix.trace_neg,
    ← mul_assoc,Matrix.trace_mul_cycle (F.sharp Z) B X]

theorem entry (Z : Matrix ι ι ℂ) (i j : ι) :
    F.coordinate Z (F.sharp (unit j i)) = Z i j := by
  rw [coordinate,F.adjoint,F.square,trace_pair]

theorem barred {Z : Matrix ι ι ℂ} (h : F.sharp Z = Zᴴ) (i j) :
    F.coordinate Z (unit i j) = conj (Z i j) := by
  rw [coordinate,h,trace_pair,Matrix.conjTranspose_apply]
  rfl

end Form

end BMSZ.Theory.SiegelGenerator
