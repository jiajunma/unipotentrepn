import CombUnipotent.Theory.SiegelGeneratorCommutator

/-! # The real compact and noncompact directions span the complex ones -/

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

theorem conjugate (h : F.Jᴴ = F.T) (W : Matrix ι ι ℂ) : (F.sharp W)ᴴ = F.sharp Wᴴ := by
  have he : F.Tᴴ = F.J := by rw [← h,Matrix.conjTranspose_conjTranspose]
  rw [F.value,F.value,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,h,he,
    Matrix.transpose_conjTranspose,Matrix.conjTranspose_transpose,mul_assoc]

theorem decompose (h : F.Jᴴ = F.T) (W : Matrix ι ι ℂ) :
    ∃ X Y : Matrix ι ι ℂ, F.sharp X = Xᴴ ∧ F.sharp Y = Yᴴ ∧ W = X + Complex.I • Y ∧
      (F.sharp W = -W → F.sharp X = -X ∧ F.sharp Y = -Y) := by
  refine ⟨(2:ℂ)⁻¹ • (W + F.sharp Wᴴ),(-Complex.I / 2) • (W - F.sharp Wᴴ),?_,?_,?_,?_⟩
  · rw [map_smul,map_add,F.square,Matrix.conjTranspose_smul,Matrix.conjTranspose_add,
      F.conjugate h,Matrix.conjTranspose_conjTranspose,add_comm]
    simp
  · rw [map_smul,map_sub,F.square,Matrix.conjTranspose_smul,Matrix.conjTranspose_sub,
      F.conjugate h,Matrix.conjTranspose_conjTranspose,← neg_sub Wᴴ (F.sharp W),smul_neg,
      ← neg_smul]
    simp [neg_div]
  · rw [smul_smul,show Complex.I * (-Complex.I/2) = (2:ℂ)⁻¹ by
      rw [← mul_div_assoc,mul_neg,Complex.I_mul_I,neg_neg,one_div]]
    module
  intro he
  have hh : F.sharp Wᴴ = -Wᴴ := by rw [← F.conjugate h,he,Matrix.conjTranspose_neg]
  simp only [map_smul,map_add,map_sub,he,hh,map_neg]
  constructor <;> module

end Form

end BMSZ.Theory.SiegelGenerator
