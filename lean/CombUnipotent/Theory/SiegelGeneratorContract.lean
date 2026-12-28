import CombUnipotent.Theory.SiegelGeneratorForm
import CombUnipotent.Theory.SiegelGeneratorUnits

/-! # Dual contractions of the compact Lie generators -/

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

theorem one_sided (Z : Matrix ι ι ℂ) :
    (∑ i, ∑ j, (Z * unit i j).trace • F.root j i) = Z - F.sharp Z := by
  have h := congrArg F.sharp (dual Z)
  simp only [map_sum,map_smul] at h
  simp only [root,← unit.eq_def,smul_sub,Finset.sum_sub_distrib,dual,h]

theorem contraction (Z : Matrix ι ι ℂ) :
    (∑ i, ∑ j, (Z * F.root i j).trace • F.root j i) = (2:ℂ) • (Z - F.sharp Z) := by
  have h (i j) : (Z * F.root i j).trace =
      (Z * unit i j).trace - (F.sharp Z * unit i j).trace := by
    rw [root,mul_sub,Matrix.trace_sub,F.adjoint]
  simp only [h,sub_smul,Finset.sum_sub_distrib,F.one_sided,F.square,two_smul]
  abel

theorem across (Z : Matrix ι ι ℂ) (f : Matrix ι ι ℂ →ₗ[ℂ] ℂ) :
    (∑ i, ∑ j, (Z * F.root i j).trace * f (F.root j i)) =
      2 * f (Z - F.sharp Z) := by
  simpa only [map_sum,map_smul,smul_eq_mul] using congrArg f (F.contraction Z)

end Form

end BMSZ.Theory.SiegelGenerator
