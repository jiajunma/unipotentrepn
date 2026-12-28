import CombUnipotent.Theory.SiegelTranslatePair

/-! # Conjugating the compact Lie algebra and its trace-dual matrix basis -/

noncomputable section

namespace BMSZ.Theory.SiegelInvariant
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap
open SiegelGenerator
open SiegelGraph
open SiegelBlock
open SiegelLength
open SiegelWitt
open SiegelRotation
open GoodIntegral.Directional Filter Topology
open scoped ContDiff
open SiegelMinor
open SiegelTranslate

open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : Bool}
variable {Q : Form ι b} {Y : Matrix ι ι ℂ} (h : Isometry Q Y)

def ad (Y : Matrix ι ι ℂ) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  (LinearMap.mulRight ℂ Yᴴ).comp (LinearMap.mulLeft ℂ Y)

theorem ad_apply (Y X : Matrix ι ι ℂ) : ad Y X = Y * X * Yᴴ := rfl

theorem adjoint (Y X : Matrix ι ι ℂ) : (ad Y X)ᴴ = ad Y Xᴴ := by
  rw [ad_apply,ad_apply,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,mul_assoc]

theorem trace (Y X Z : Matrix ι ι ℂ) :
    (X * ad Y Z).trace = (ad Yᴴ X * Z).trace := by
  rw [ad_apply,ad_apply,Matrix.conjTranspose_conjTranspose,← mul_assoc,Matrix.trace_mul_cycle]
  simp only [mul_assoc]

include h

theorem sharp (X) : Q.sharp (ad Y X) = ad Y (Q.sharp X) := by
  rw [ad_apply,ad_apply,Q.reverse,Q.reverse,h.adjoint.compatible,h.compatible,
    Matrix.conjTranspose_conjTranspose,mul_assoc]

theorem real {X} (hr : Q.sharp X = Xᴴ) : Q.sharp (ad Y X) = (ad Y X)ᴴ := by
  rw [sharp h,hr,adjoint]

theorem skew {X} (hs : Q.sharp X = -X) : Q.sharp (ad Y X) = -ad Y X := by
  rw [sharp h,hs,map_neg]

theorem inverse (X) : ad Y (ad Yᴴ X) = X := by
  simp only [ad_apply,Matrix.conjTranspose_conjTranspose,← mul_assoc,
    mul_eq_one_comm.mp h.unitary,one_mul]
  rw [mul_assoc,mul_eq_one_comm.mp h.unitary,mul_one]

theorem dual (X) : (∑ i, ∑ j, (X * ad Y (SiegelGenerator.unit i j)).trace •
    ad Y (SiegelGenerator.unit j i)) = X := by
  have he := congrArg (ad Y) (SiegelGenerator.dual (ad Yᴴ X))
  simp only [map_sum,map_smul,inverse h] at he
  simp only [trace]
  exact he

end BMSZ.Theory.SiegelInvariant
