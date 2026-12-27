import CombUnipotent.Specht.FourierSigns
import Mathlib.Data.Nat.Choose.Sum

/-! # The split Cartan summands of Counting, Proposition 8.2

For the split Cartan of SO(n,n), the two real blocks have sizes c and d with c+d=n.
The induced trivial representation has dimension equal to the index of its inducing
subgroup. Restriction to the even signed group leaves that dimension unchanged.
-/

noncomputable section

namespace BMSZ.Counting.Wreath.TypeD
open Equiv Finset SignedPerm Roots
open scoped Classical

/-- The printed inclusion uses the even signed group on the first block. -/
def splitEmbedding (prime : Bool) (c d : ℕ) :=
  join (rowSub (Fin c) prime).subtype (rowSub (Fin d) false).subtype

theorem splitEmbedding_injective (prime : Bool) (c d : ℕ) :
    Function.Injective (splitEmbedding prime c d) := by
  intro x y h
  have he : (x.1.val, x.2.val) = (y.1.val, y.2.val) := blocks_injective h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))

private theorem signed_order (I : Type) [Fintype I] :
    Nat.card (SignedPerm I) = (Fintype.card I).factorial * 2 ^ Fintype.card I := by
  rw [card_signed]
  simp only [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fun, Fintype.card_bool]

theorem split_row_index (prime : Bool) (c : ℕ) :
    (rowSub (Fin c) prime).index = if prime = true ∧ c ≠ 0 then 2 else 1 := by
  cases prime with
  | false => simp [rowSub]
  | true =>
    cases c with
    | zero =>
      have h : even (Fin 0) = ⊤ := by
        ext g
        simp [mem_even, parity_apply]
      simp [rowSub, h]
    | succ c => simp [rowSub, (signed_cut (Fin (c+1))).two]

/-- The exceptional factor of two applies to every positive c in the printed formula. -/
theorem split_index (prime : Bool) (c d : ℕ) :
    (splitEmbedding prime c d).range.index =
      (c+d).choose c * (if prime = true ∧ c ≠ 0 then 2 else 1) := by
  have hcard : Nat.card (splitEmbedding prime c d).range =
      Nat.card (rowSub (Fin c) prime) * Nat.card (SignedPerm (Fin d)) := by
    rw [← show Nat.card (rowSub (Fin d) false) = Nat.card (SignedPerm (Fin d)) from
      Subgroup.card_top, ← Nat.card_prod]
    exact Nat.card_range_of_injective (splitEmbedding_injective prime c d)
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := (splitEmbedding prime c d).range))
  rw [Subgroup.index_mul_card, hcard, ← split_row_index, mul_assoc, ← mul_assoc
    (rowSub (Fin c) prime).index, Subgroup.index_mul_card, signed_order, signed_order, signed_order,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, pow_add]
  have he := Nat.add_choose_mul_factorial_mul_factorial d c
  rw [add_comm d c] at he
  rw [← he]
  ac_rfl

/-- Total dimension of the split Cartan part before any isotypic projection. -/
def splitDimension (prime : Bool) (n : ℕ) :=
  ∑ c ∈ range (n+1), (splitEmbedding prime c (n-c)).range.index

theorem split_dimension (prime : Bool) (n : ℕ) :
    splitDimension prime n = if prime then 2 ^ (n+1) - 1 else 2 ^ n := by
  have he : splitDimension prime n =
      ∑ c ∈ range (n+1), n.choose c * (if prime = true ∧ c ≠ 0 then 2 else 1) := by
    refine sum_congr rfl fun c hc ↦ ?_
    rw [split_index, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hc))]
  rw [he]
  cases prime with
  | false => simp [Nat.sum_range_choose]
  | true =>
    have h := Nat.sum_range_choose n
    rw [sum_range_succ', Nat.choose_zero_right] at h
    rw [sum_range_succ', pow_succ]
    simp only [true_and, Nat.succ_ne_zero, ne_eq, not_false_eq_true, ite_true, not_true_eq_false,
      ite_false, Nat.choose_zero_right, mul_one, ← sum_mul]
    omega

end BMSZ.Counting.Wreath.TypeD
