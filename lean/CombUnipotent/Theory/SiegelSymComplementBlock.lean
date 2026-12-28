import CombUnipotent.Theory.SiegelSymLabelsUnique

/-! # Jacobi's complementary minor identity by column replacement -/

noncomputable section

namespace BMSZ.Theory.SiegelSymSpectrum
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace
open GoodIntegral.OscillatorChoice.Rallis
open GoodIntegral.OscillatorChoice
attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

open Module ClassicalGroup.Family
open SiegelBarrier (Simple Stable Coefficient Weight)
open Fischer SiegelSymmetric SiegelCongruence SiegelSymCasimir
open Skew.Compact (Adjacent liftWeight)
open ClassicalGroup.Family.SiegelFactors
open Tube (star)
open Fischer.Motion
open scoped Matrix
open Tube (generated contains generated_le stable_generated finite_generated)
open Skew (Entries row)
open MvPolynomial
open SiegelJacobi (entry minor minor_ne)
open Skew.Compact (column)
open Matrix (fromBlocks)

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (A B : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ)

theorem complement_block (h : A * B = 1) :
    A.det * (B.submatrix Sum.inl Sum.inl).det = (A.submatrix Sum.inr Sum.inr).det := by
  let T := fromBlocks (B.submatrix Sum.inl Sum.inl) 0 (B.submatrix Sum.inr Sum.inl)
    (1 : Matrix κ κ ℂ)
  have h₁ (k : ι ⊕ κ) (j : ι) : T k (.inl j) = B k (.inl j) := by cases k <;> rfl
  have h₂ (k : ι ⊕ κ) (j : κ) : T k (.inr j) = (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) k (.inr j) := by
    cases k <;> simp [T,Matrix.one_apply]
  have ht : A * T =
      fromBlocks (1 : Matrix ι ι ℂ) (A.submatrix Sum.inl Sum.inr)
        0 (A.submatrix Sum.inr Sum.inr) := by
    ext i j
    cases j with
    | inl j =>
      rw [Matrix.mul_apply]
      simp only [h₁]
      rw [← Matrix.mul_apply,h]
      cases i <;> simp [Matrix.one_apply]
    | inr j =>
      rw [Matrix.mul_apply]
      simp only [h₂]
      rw [← Matrix.mul_apply,Matrix.mul_one]
      cases i <;> rfl
  have hv := congrArg Matrix.det ht
  rw [Matrix.det_mul,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul] at hv
  simpa only [T,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,mul_one] using hv

end BMSZ.Theory.SiegelSymSpectrum
