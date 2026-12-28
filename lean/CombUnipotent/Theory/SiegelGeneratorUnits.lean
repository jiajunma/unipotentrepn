import CombUnipotent.Theory.SiegelMinorRows

/-! # Elementary matrix contractions -/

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

abbrev unit (i j : ι) : Matrix ι ι ℂ := Matrix.single i j 1

theorem rebuild (Z : Matrix ι ι ℂ) : (∑ i, ∑ j, Matrix.single i j (Z i j)) = Z := by
  ext k l
  rw [Matrix.sum_apply,Finset.sum_eq_single k]
  · rw [Matrix.sum_apply,Finset.sum_eq_single l]
    · rw [Matrix.single_apply,ite_eq_left ⟨rfl,rfl⟩]
    · intro j _ hj
      rw [Matrix.single_apply,ite_eq_right (fun h ↦ hj h.2)]
    simp
  · intro i _ hi
    rw [Matrix.sum_apply]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [Matrix.single_apply,ite_eq_right (fun h ↦ hi h.1)]
  simp

theorem trace_pair (Z : Matrix ι ι ℂ) (i j : ι) : (Z * unit i j).trace = Z j i := by
  rw [unit,Matrix.trace_mul_single]
  exact one_smul _ _

theorem dual (Z : Matrix ι ι ℂ) :
    (∑ i, ∑ j, (Z * unit i j).trace • unit j i) = Z := by
  rw [Finset.sum_comm]
  simp only [trace_pair,unit,Matrix.smul_single,smul_eq_mul,mul_one,rebuild]

theorem sandwich (Z : Matrix ι ι ℂ) : (∑ i, ∑ j, unit i j * Z * unit i j) = Zᵀ := by
  simp only [unit,Matrix.single_mul_mul_single,one_mul,mul_one]
  exact rebuild Zᵀ

theorem diagonal : (∑ i : ι, ∑ j, unit i j * unit j i) =
    (Fintype.card ι : ℂ) • (1 : Matrix ι ι ℂ) := by
  have h (i j : ι) : unit i j * unit j i = unit i i := by
    simpa only [mul_one,unit,Matrix.one_apply_eq] using
      Matrix.single_mul_mul_single i j j i (1:ℂ) (1 : Matrix ι ι ℂ) 1
  simp only [h,Finset.sum_const,Finset.card_univ,← Finset.smul_sum,unit,Matrix.sum_single_one,
    Nat.cast_smul_eq_nsmul]

end BMSZ.Theory.SiegelGenerator
