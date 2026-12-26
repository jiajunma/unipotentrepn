import CombUnipotent.Cell.Strings

/-! # All Cartan weights of the residual and symmetric factors -/

namespace BMSZ.Counting.Symbols
open Equiv Finset

noncomputable section
open scoped Classical

open DualPart.Weyl Wreath Wreath.Source

variable {b : Board} {m d : ℕ → ℕ} {N r : ℕ} {P Q : Pair}

open DualPart Orbit Diagonal

variable {xs : DualPart} {p : ℕ} {z : ℤ}

theorem freq_zero (b : Board) (m : ℕ → ℕ) (p : ℕ) (z : ℤ) :
    freq (coords b m p 0) z = if z = 0 then b.k else 0 := by
  change (∑ _ : Paired.Doubled (Fin 0) ⊕ Fin b.k, if (0 : ℤ) = z then 1 else 0) = _
  simp [Paired.Doubled,eq_comm]

theorem freq_next (b : Board) (m : ℕ → ℕ) (p N : ℕ) (z : ℤ) :
    freq (coords b m p (N+1)) z =
      freq (coords b m p N) z + if z = blockValue p N then m N else 0 := by
  change (∑ i : (source b m N).K ⊕ Fin (m N),
    if Sum.elim (coords b m p N) (fun _ ↦ blockValue p N) i = z then 1 else 0) = _
  rw [Fintype.sum_sum_type]
  refine congrArg ((freq (coords b m p N) z) + ·) ?_
  simp [eq_comm]

theorem freq_origin (b : Board) (m : ℕ → ℕ) (p N : ℕ) :
    freq (coords b m p N) 0 = b.k := by
  induction N with
  | zero => rw [freq_zero,ite_eq_left rfl]
  | succ N ih => rw [freq_next,ite_eq_right (value_pos _ _).ne,add_zero,ih]

theorem freq_at (b : Board) (m : ℕ → ℕ) (p N t : ℕ) :
    freq (coords b m p N) (blockValue p t) = if t < N then m t else 0 := by
  induction N with
  | zero => rw [freq_zero,ite_eq_right (value_pos _ _).ne',ite_eq_right (Nat.not_lt_zero _)]
  | succ N ih =>
    rw [freq_next,ih]
    by_cases h : t = N
    · subst t; simp
    unfold blockValue
    split_ifs <;> omega

theorem freq_absent (b : Board) (m : ℕ → ℕ) (N : ℕ) (hz : z ≠ 0)
    (h : ∀ t, z ≠ blockValue p t) : freq (coords b m p N) z = 0 := by
  induction N with
  | zero => rw [freq_zero,ite_eq_right hz]
  | succ N ih => rw [freq_next,ite_eq_right (h N),ih,add_zero]

theorem freq_cartan (b : Board) (hs : xs.SortedGE) (hp : ∀ x ∈ xs, x%2 = p)
    (hl : p < 2) (hz : 0 < z) :
    freq (coords b (factors xs) p (halves xs 0)) z =
    freq (stringWeight (μ := diagram xs hs)) z := by
  rw [freq_strings hs hp]
  by_cases he : z%2 = p
  · rw [ite_eq_left he]
    exact freq_absent _ _ _ hz.ne' (by intro t; unfold blockValue; omega)
  obtain ⟨t,rfl⟩ : ∃ t, z = blockValue p t :=
    ⟨(z.toNat - 1 - p)/2,by unfold blockValue; omega⟩
  rw [ite_eq_right he,freq_at]
  have ht : (blockValue p t).natAbs = 2*t+1+p := by unfold blockValue; omega
  rw [ht]
  have hw : factors xs t = width xs (2*t+1+p) := by
    unfold factors
    rcases (show p = 0 ∨ p = 1 by omega) with rfl|rfl
    · rfl
    exact no_break fun x hx ↦ by have := hp x hx; omega
  rw [← hw]
  by_cases hh : t < halves xs 0
  · exact ite_eq_left hh
  · rw [ite_eq_right hh,(widths hs).stop (le_of_not_gt hh)]

end

end BMSZ.Counting.Symbols
