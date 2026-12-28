import CombUnipotent.Theory.MixedBoundColumnsLoss

/-! # Strictness from even ranks -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open scoped Classical
open Orbit

variable {a b l : ℕ} {xs ys : DualPart} {o : Bool}


theorem tail_even (h : EvenRanks o (ranks xs)) :
    EvenRanks (!o) (ranks xs.tail) := by
  intro i hi
  rw [ranks,← List.drop_one,List.drop_drop,add_comm]
  exact h (i+1) (by cases o <;> simp at hi ⊢ <;> omega)

theorem term_strict (h : b < a) (hr : o = true → b+1 < a) :
    term o b - term o a < 2 * (b:ℤ) * (b - (a:ℤ)) := by
  cases o with
  | false =>
    have hp : 0 < ((a:ℤ)-b)*((a:ℤ)-b+1) := mul_pos (by omega) (by omega)
    simp only [term, Bool.false_eq_true, ↓reduceIte]
    nlinarith
  | true =>
    have he := hr rfl
    have hp : 0 < ((a:ℤ)-b)*((a:ℤ)-b-1) := mul_pos (by omega) (by omega)
    simp only [term, ↓reduceIte]
    nlinarith

theorem header (hs : (b::ys).SortedGE) (h : ∀ i, ranks xs i ≤ ranks (b::ys) i)
    (he : xs.sum = (b::ys).sum) (hx : EvenRanks o (ranks xs)) (hy : EvenRanks o (ranks (b::ys)))
    (hc : cost o xs ≤ cost o (b::ys)) : first xs = b := by
  have h₀ : xs.tail.sum ≤ ys.sum := tail_ranks h 0
  rw [sum_split xs,List.sum_cons] at he
  by_contra hn
  have ht := term_strict (a := first xs) (b := b) (o := o) (by omega) (by
    rintro rfl
    have h₁ : ys.sum % 2 = 0 := hy 1 rfl
    have h₂ : xs.tail.sum % 2 = 0 := by
      rw [← List.drop_one]
      exact hx 1 rfl
    omega)
  obtain ⟨hb,hy'⟩ := sorted_cons.mp hs
  have hl := loss (!o) hy' (tail_ranks h)
  have hm : 2 * (first ys : ℤ) * ((ys.sum:ℤ) - xs.tail.sum) ≤
      2 * (b:ℤ) * ((ys.sum:ℤ) - xs.tail.sum) :=
    mul_le_mul_of_nonneg_right (by omega) (by omega)
  have hu : (ys.sum:ℤ) - xs.tail.sum = (first xs:ℤ) - b := by omega
  rw [cost,cost_step o xs] at hc
  have hv := hl.trans hm
  rw [hu] at hv
  linarith

end BMSZ.Theory.MixedBound
