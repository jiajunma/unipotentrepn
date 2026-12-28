import CombUnipotent.Theory.SiegelSymComplementBlock

/-! # A split ordered by the initial rows and the reversed final rows -/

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

variable {n r : ℕ}

def split (h : r ≤ n) : Fin r ⊕ Fin (n-r) ≃ Fin n :=
  Equiv.ofBijective (Sum.elim (Fin.castLE h) (fun j ↦ (Fin.castLE (Nat.sub_le n r) j).rev)) <| by
    constructor
    · rintro (i|i) (j|j) he <;> simp only [Sum.elim_inl,Sum.elim_inr] at he
      · exact congrArg Sum.inl (Fin.ext (congrArg (@Fin.val n) he))
      · have := congrArg Fin.val he; simp only [Fin.val_rev,Fin.val_castLE] at this; omega
      · have := congrArg Fin.val he; simp only [Fin.val_rev,Fin.val_castLE] at this; omega
      · exact congrArg Sum.inr (Fin.ext (congrArg (@Fin.val n) (Fin.rev_injective he)))
    intro i
    by_cases hi : i.val < r
    · exact ⟨.inl ⟨i,hi⟩,rfl⟩
    have he : i.rev.val < n-r := by rw [Fin.val_rev]; omega
    exact ⟨.inr ⟨i.rev,he⟩,Fin.rev_rev i⟩

theorem complement (h : r ≤ n) {A B : Matrix (Fin n) (Fin n) ℂ} (ha : A * B = 1) :
    A.det * (B.submatrix (Fin.castLE h) (Fin.castLE h)).det =
      (A.submatrix (fun j ↦ (Fin.castLE (Nat.sub_le n r) j).rev)
        (fun j ↦ (Fin.castLE (Nat.sub_le n r) j).rev)).det := by
  have he : A.submatrix (split h) (split h) * B.submatrix (split h) (split h) = 1 := by
    rw [Matrix.submatrix_mul_equiv,ha,Matrix.submatrix_one_equiv]
  have ht := complement_block _ _ he
  rw [Matrix.det_submatrix_equiv_self] at ht
  exact ht

end BMSZ.Theory.SiegelSymSpectrum
