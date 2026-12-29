import CombUnipotent.Theory.JAMSCharacter
import CombUnipotent.Unitary.Infinitesimal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-! # Squared lengths of the doubled strings and their strict merge inequality -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.NeutralSquare
open BMSZ.Theory BMSZ.Theory.Paper.JAMS BMSZ.Orbit

theorem rho_square_shift (n : ℕ) (i : Fin n) :
    Family.linear.twiceRho (n + 1) i.succ.val = Family.linear.twiceRho n i.val - 1 := by
  change ((↑(n + 1 : ℕ) : ℤ) - 1 - 2 * ↑(i.val + 1)) =
    (↑n : ℤ) - 1 - 2 * ↑i.val - 1
  push_cast
  ring

theorem square_tail {n : ℕ} (u : Fin n → ℤ) (h : ∑ i, u i = 0) :
    (∑ i, (u i - 1) ^ 2) = (∑ i, u i ^ 2) + (n : ℤ) := by
  simp_rw [show ∀ i, (u i - 1) ^ 2 = u i ^ 2 - 2 * u i + 1 from fun i => by ring]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h]
  simp

theorem row_as_rho (n : ℕ) :
    UnitaryLift.row n = (Finset.univ : Finset (Fin n)).val.map (fun i ↦ Family.linear.twiceRho n i.val) := by
  cases n with
  | zero => simp [UnitaryLift.row]
  | succ n =>
    rw [UnitaryLift.row]
    congr 1
    funext i
    simp only [StringSpace.twice, Family.twiceRho, Nat.cast_succ]
    ring

theorem sorted_squares (l : Multiset ℤ) :
    ((l.sort (· ≥ ·)).map (fun z : ℤ ↦ z ^ 2)).sum = (l.map (fun z : ℤ ↦ z ^ 2)).sum := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.sort_eq]

theorem getD_squares (l : List ℤ) {n : ℕ} (hl : l.length = n) :
    (∑ i : Fin n, (l.getD i.val 0) ^ 2) = (l.map (fun z : ℤ ↦ z ^ 2)).sum := by
  subst n
  calc
    (∑ i : Fin l.length, (l.getD i.val 0) ^ 2) =
        ∑ i : Fin l.length, (l.get i) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      simp [List.getD_eq_getElem, i.isLt]
    _ = (l.map (fun z : ℤ ↦ z ^ 2)).sum := by
      rw [← List.sum_ofFn]
      apply congrArg List.sum
      change List.ofFn ((fun z : ℤ ↦ z ^ 2) ∘ l.get) = _
      rw [← List.map_ofFn, List.ofFn_get]

theorem row_merge_strict {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    0 < 3 * (a : ℤ) * (b : ℤ) * ((a : ℤ) + b) := by
  have ha' : 0 < (a : ℤ) := by exact_mod_cast ha
  have hb' : 0 < (b : ℤ) := by exact_mod_cast hb
  exact mul_pos (mul_pos (mul_pos (by decide : (0 : ℤ) < 3) ha') hb') (add_pos ha' hb')

theorem scalar_sign (s r : ℤ) (h : s < r) :
    (((((s : ℂ) - (r : ℂ)) / 4) : ℂ).re) < 0 := by
  rw [show ((s : ℂ) - (r : ℂ)) / 4 =
      (((s : ℝ) - (r : ℝ)) / 4 : ℝ) by push_cast; rfl,
    Complex.ofReal_re]
  exact div_neg_of_neg_of_pos (sub_neg.mpr (by exact_mod_cast h)) (by norm_num)

end BMSZ.Theory.Paper.JAMS.NeutralSquare
