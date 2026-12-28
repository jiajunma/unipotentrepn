import CombUnipotent.Theory.SiegelGeneratorForm
import CombUnipotent.Theory.SiegelGeneratorUnits

/-! # The compact quadratic operator on the standard module -/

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

theorem mixed : (∑ i, ∑ j, F.sharp (unit i j) * unit j i) =
    sign b • (1 : Matrix ι ι ℂ) := by
  have h (i j : ι) : F.sharp (unit i j) * unit j i =
      F.T * (unit j i * F.J * unit j i) := by
    simp only [F.value,unit,Matrix.transpose_single,mul_assoc]
  rw [Finset.sum_comm]
  simp only [h,← Matrix.mul_sum,sandwich,F.symmetry,Matrix.mul_smul,F.left]

theorem opposite : (∑ i, ∑ j, unit i j * F.sharp (unit j i)) =
    sign b • (1 : Matrix ι ι ℂ) := by
  have h (i j : ι) : unit i j * F.sharp (unit j i) =
      (unit i j * F.T * unit i j) * F.J := by
    simp only [F.value,unit,Matrix.transpose_single,mul_assoc]
  simp only [h,← Matrix.sum_mul,sandwich,F.inverse_symmetry,Matrix.smul_mul,F.left]

theorem quadratic : (∑ i, ∑ j, F.root i j * F.root j i) =
    (2 * (Fintype.card ι - sign b) : ℂ) • (1 : Matrix ι ι ℂ) := by
  have hs : (∑ i, ∑ j, F.sharp (unit i j) * F.sharp (unit j i)) =
      (Fintype.card ι:ℂ) • (1 : Matrix ι ι ℂ) := by
    rw [Finset.sum_comm]
    have h₁ : F.sharp 1 = 1 := by rw [F.value,Matrix.transpose_one,mul_one,F.left]
    have h := congrArg F.sharp (diagonal (ι := ι))
    simpa only [map_sum,F.reverse,map_smul,h₁] using h
  have he (i j) : F.root i j = unit i j - F.sharp (unit i j) := rfl
  simp only [he,sub_mul,mul_sub,Finset.sum_sub_distrib,diagonal,F.mixed,F.opposite,hs]
  rw [← mul_sub,mul_smul,two_smul,sub_smul]
  abel

theorem normalized {q : ℕ}
    (h : Fintype.card ι = if b then 2*q else 2*q+1) :
    (∑ i, ∑ j, F.root j i * F.root i j) =
      (2 * (2*q + (SiegelCasimir.offset b:ℂ))) • (1 : Matrix ι ι ℂ) := by
  rw [Finset.sum_comm,F.quadratic,h]
  cases b <;> simp [sign,SiegelCasimir.offset]

end Form

end BMSZ.Theory.SiegelGenerator
