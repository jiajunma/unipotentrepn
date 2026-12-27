import CombUnipotent.Cartans.QuatGeometric

/-! # The coordinate toggle from the actual signs in Counting (8.4) -/

noncomputable section

namespace BMSZ.Counting.CartanQ
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB CartanSp
open scoped Classical

open Cartans Orbit Diagonal Continuation
variable {xs : DualPart} {s : Analysis.Kind}

/-- Whether the branch differs from the all-positive convention depends
only on the parity of the number of negative entries. -/
theorem changed_iff (xs : DualPart) (s : Analysis.Kind) (m : ℕ) :
    changed xs s (branch (nb xs s) m) = true ↔ ¬Even m := by
  rw [changed,decide_eq_true_eq,Nat.even_iff]
  have hn : nb xs s / 2 % 2 = 0 ∨ nb xs s / 2 % 2 = 1 := by omega
  have hm : m % 2 = 0 ∨ m % 2 = 1 := by omega
  rcases hn with hn|hn <;> rcases hm with hm|hm <;> simp [branch,hn,hm]

theorem toggle_eq (n : ℕ) (x : Letters n → ℤ) :
    parity (toggleSign n (changed xs s (branch (nb xs s) (negatives x)))) =
      parity (signOf x) := by
  by_cases hn : n = 0
  · subst n
    simp [toggleSign,parity_apply,Letters,Doubled]
  rw [toggle_parity hn,sign_parity,neg_one_pow_eq_ite]
  simp only [changed_iff]
  by_cases he : Even (negatives x) <;> simp [he]

/-- The coordinate change used in the table and the change obtained by
reversing every negative letter differ by an element of the even subgroup. -/
theorem relative_even (n : ℕ) (x : Letters n → ℤ) :
    toggleSign n (changed xs s (branch (nb xs s) (negatives x))) * (signOf x)⁻¹ ∈ even _ := by
  rw [mem_even,map_mul,toggle_eq,Wreath.parity_inv,parity_sq]

theorem oriented_sign (n : ℕ) (x : Letters n → ℤ) :
    parity (alternate (Fin n)) *
      parity (toggleSign n (changed xs s (branch (nb xs s) (negatives x)))) =
      (branch (2*n) (negatives x)).eigen := by
  rw [toggle_eq,← orientation_factor,Fintype.card_fin]

end BMSZ.Counting.CartanQ
