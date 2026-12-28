import CombUnipotent.Theory.SiegelPrincipalWordPolynomial

/-! # Counting how many leading minors see each diagonal coordinate -/

noncomputable section

namespace BMSZ.Theory.SiegelPrincipalWord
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
open SiegelHighest SiegelJet
open scoped Matrix Matrix.Norms.Operator

variable {m n r N : ℕ} {b : Bool} {Q : Form (Fin m) b} {x : Fin n → ℕ}
  {i j : Fin m} {X Y Z : Mat m}

theorem column (hx : Antitone x) (i : Fin n) (j : ℕ) :
    i.val < height x j ↔ j < x i := by
  let T := Finset.univ.filter fun r ↦ j < x r
  constructor
  · intro hi
    by_contra h
    have he : T ⊆ Finset.Iio i := by
      intro r hr
      apply Finset.mem_Iio.mpr
      exact lt_of_not_ge fun hr' ↦ h ((Finset.mem_filter.mp hr).2.trans_le (hx hr'))
    have hl := Finset.card_le_card he
    rw [Fin.card_Iio] at hl
    exact hi.not_ge hl
  intro hi
  have he : Finset.Iic i ⊆ T := by
    intro r hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi.trans_le (hx (Finset.mem_Iic.mp hr))⟩
  have hl := Finset.card_le_card he
  rw [Fin.card_Iic] at hl
  exact hl

theorem diagonalCount (hx : Antitone x) (hb : ∀ i, x i ≤ N) (i : Fin m) :
    ∑ j ∈ Finset.range N, (if i.val < height x j then (1:ℂ) else 0) = SiegelHighest.pad x i := by
  by_cases hi : i.val < n
  · let r : Fin n := ⟨i.val,hi⟩
    have he : (Finset.range N).filter (fun j ↦ i.val < height x j) = Finset.range (x r) := by
      ext j
      rw [Finset.mem_filter,Finset.mem_range,Finset.mem_range]
      change _ ∧ r.val < height x j ↔ _
      rw [column hx]
      exact ⟨And.right,fun hj ↦ ⟨hj.trans_le (hb _),hj⟩⟩
    rw [← Finset.sum_filter,he,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,
      SiegelHighest.pad,dite_eq_left hi]
  rw [SiegelHighest.pad,dite_eq_right hi]
  exact Finset.sum_eq_zero (fun j _ ↦ ite_eq_right (fun hj ↦ hi (hj.trans_le (bound x j))))

end BMSZ.Theory.SiegelPrincipalWord
