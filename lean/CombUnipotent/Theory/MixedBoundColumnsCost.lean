import CombUnipotent.Orbit.ComplexPartition

/-! # The centralizer expression in columns -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open scoped Classical
open Orbit

variable {a b l : ℕ} {xs ys : DualPart} {o : Bool}


/-- Orthogonal columns start with the minus sign and symplectic
columns start with the plus sign. -/
def term (o : Bool) (a : ℕ) : ℤ :=
  (a:ℤ)^2 + if o then -(a:ℤ) else (a:ℤ)

/-- Twice the dimension of the nilpotent centralizer. Terminal
zero columns have no effect. -/
def cost (o : Bool) : DualPart → ℤ
  | [] => 0
  | a::xs => term o a + cost (!o) xs

theorem term_zero (o : Bool) : term o 0 = 0 := by simp [term]

theorem term_compare (o : Bool) (a b : ℕ) :
    term o b - term o a ≤ 2 * (b:ℤ) * (b - (a:ℤ)) := by
  have hn (x : ℤ) : 0 ≤ x * (x+1) := by
    rcases le_or_gt 0 x with h|h
    · exact mul_nonneg h (by omega)
    exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  cases o
  · simp only [term, Bool.false_eq_true, ↓reduceIte]
    nlinarith [hn ((a:ℤ) - b)]
  simp only [term, ↓reduceIte]
  nlinarith [hn ((b:ℤ) - a)]

theorem cost_nonneg (o : Bool) (xs : DualPart) : 0 ≤ cost o xs := by
  induction xs generalizing o with
  | nil => exact le_rfl
  | cons a xs ih =>
    have h := term_compare o a 0
    rw [term_zero] at h
    simp only [Nat.cast_zero,mul_zero,zero_mul] at h
    exact add_nonneg (by omega : 0 ≤ term o a) (ih _)

end BMSZ.Theory.MixedBound
