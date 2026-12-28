import CombUnipotent.Theory.SiegelComponentRows

/-! # The single column changed by removing a box -/

noncomputable section

namespace BMSZ.Theory.SiegelMinor
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelSteps
variable {n : ℕ} {x : Fin n → ℕ} {i : Fin n}

def height (x : Fin n → ℕ) (j : ℕ) := (Finset.univ.filter fun r ↦ j < x r).card

theorem unchanged (h : 0 < x i) {j : ℕ} (hj : j ≠ x i - 1) :
    height (down x i) j = height x j := by
  unfold height
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro r _
  by_cases hr : r = i
  · subst r
    rw [down,Function.update_self]
    omega
  rw [down,Function.update_of_ne hr]

theorem old (hx : Antitone x) (h : 0 < x i) (hy : Antitone (down x i)) :
    height x (x i - 1) = i.val + 1 := by
  have he : Finset.univ.filter (fun r ↦ x i - 1 < x r) = Finset.Iic i := by
    ext r
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Iic]
    constructor
    · intro hr
      by_contra! hh
      have ht := hy hh.le
      rw [down,Function.update_of_ne hh.ne',Function.update_self] at ht
      omega
    intro hh
    have := hx hh
    omega
  rw [height,he,Fin.card_Iic]

theorem smaller (hx : Antitone x) (h : 0 < x i) (hy : Antitone (down x i)) :
    height (down x i) (x i - 1) = i.val := by
  have he : Finset.univ.filter (fun r ↦ x i - 1 < down x i r) = Finset.Iio i := by
    ext r
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Iio]
    constructor
    · intro hr
      by_contra! hh
      have ht := hy hh
      have : down x i i = x i - 1 := Function.update_self _ _ _
      omega
    intro hh
    rw [down,Function.update_of_ne hh.ne]
    have := hx hh.le
    omega
  rw [height,he,Fin.card_Iio]

end BMSZ.Theory.SiegelMinor
