import CombUnipotent.Annihilator.RealWall
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic

/-! # A positive perturbation below all the next integral levels
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.RealWall
open scoped Classical

theorem next_level {I : Type*} [Fintype I] (x s : I → ℝ) (hs : ∀ i, 0 < s i) :
    ∃ e : ℝ, 0 < e ∧ ∀ i, ∀ k : ℤ, x i + e * s i - (k : ℝ) ≠ 0 ∧
      0 ≤ (x i - (k : ℝ)) / (x i + e * s i - (k : ℝ)) := by
  let d (i : I) := ((⌊x i⌋ : ℝ) + 1 - x i) / s i
  have hd (i : I) : 0 < d i :=
    div_pos (sub_pos.mpr (Int.lt_floor_add_one _)) (hs i)
  by_cases h : Finset.Nonempty (Finset.univ : Finset I)
  · obtain ⟨j, _, hj⟩ := Finset.exists_min_image _ d h
    refine ⟨d j / 2, half_pos (hd j), fun i k ↦ ?_⟩
    have hi : d j / 2 < d i :=
      (half_lt_self (hd j)).trans_le (hj i (Finset.mem_univ i))
    have hu := (lt_div_iff₀ (hs i)).mp hi
    apply shift_gap
    · exact lt_add_of_pos_right _ (mul_pos (half_pos (hd j)) (hs i))
    · linarith
  · exact ⟨1, zero_lt_one, fun i ↦ (h ⟨i, Finset.mem_univ i⟩).elim⟩

end BMSZ.Counting.Continuation.AV.RealWall
