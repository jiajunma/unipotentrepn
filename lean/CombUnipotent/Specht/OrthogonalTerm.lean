import CombUnipotent.Specht.LinearTests

/-! # Type D in Proposition 8.2, before and after removing the prime -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open Paired SignedPerm

namespace TypeD

abbrev Coordinates (t s r c d : ℕ) :=
  Doubled (Fin t) ⊕ ((Fin s ⊕ Fin r) ⊕ (Fin c ⊕ Fin d))

abbrev Factors (prime : Bool) (t s r c d : ℕ) :=
  H (Fin t) × ((SignedPerm (Fin s) × SignedPerm (Fin r)) ×
    (rowSub (Fin c) prime × rowSub (Fin d) false))

def embed (prime : Bool) (t s r c d : ℕ) :
    Factors prime t s r c d →* SignedPerm (Coordinates t s r c d) :=
  join (H _).subtype (join (join (MonoidHom.id _) (MonoidHom.id _))
    (join (rowSub _ prime).subtype (rowSub _ false).subtype))

def inducing (prime : Bool) (t s r c d : ℕ) : Factors prime t s r c d →* ℂ :=
  pairChar eta (pairChar (pairChar barSign barSign) (pairChar 1 1))

/-- Restriction of the induction in Proposition 8.2 to the even subgroup,
tested against the trivial representation of that subgroup. -/
def term (prime : Bool) (t s r c d : ℕ) :=
  restricted (even _) (embed prime t s r c d) (inducing prime t s r c d) (characterLine 1)

variable (prime : Bool) (t s r c d : ℕ)

theorem test_full (p : Bool) :
    inducedMultiplicity (embed prime t s r c d) (inducing prime t s r c d)
      (characterLine (power p)) =
    if t = 0 ∧ s ≤ 1 ∧ r ≤ 1 ∧ (p = false ∨
      (s = 0 ∧ r = 0 ∧ (prime = true ∨ c = 0) ∧ d = 0)) then 1 else 0 := by
  rw [embed,inducing,line_join,line_join,line_join,line_join,
    eta_test,column_test,column_test,row_test,row_test]
  cases p <;> simp only [Fintype.card_fin, Bool.false_eq_true, Bool.true_eq_false,
    false_or,true_or,and_true,ite_true,mul_one]
  · split_ifs <;> simp_all
  · split_ifs <;> simp_all

theorem test (h : 0 < 2*t + s + r + c + d) :
    term prime t s r c d =
      (if t = 0 ∧ s ≤ 1 ∧ r ≤ 1 then 1 else 0) +
      (if prime = true ∧ t = 0 ∧ s = 0 ∧ r = 0 ∧ d = 0 then 1 else 0) := by
  have hc : 0 < Fintype.card (Coordinates t s r c d) := by
    simp [Coordinates,Doubled]; omega
  let := Fintype.card_pos_iff.mp hc
  rw [term,(signed_cut _).restriction,twist_one,
    ← power_false,← power_true,test_full,test_full]
  simp only [Bool.true_eq_false, false_or,true_or,and_true]
  split_ifs <;> simp_all

/-- The only spurious term comes from the all-$c$ summand. -/
theorem discrepancy (h : 0 < 2*t + s + r + c + d) :
    term true t s r c d = term false t s r c d +
      if t = 0 ∧ s = 0 ∧ r = 0 ∧ d = 0 then 1 else 0 := by
  simp [test _ _ _ _ _ _ h]

end TypeD

end BMSZ.Counting.Wreath
