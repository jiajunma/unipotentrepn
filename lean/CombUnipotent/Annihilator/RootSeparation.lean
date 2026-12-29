import CombUnipotent.Annihilator.ReducedRoots
import CombUnipotent.Annihilator.PositiveSum
import CombUnipotent.Annihilator.CartanProduct

/-! # Separation of distinct positive roots by their Cartan product
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

/-- A positive multiple cannot point into the negative cone. -/
theorem proportional_pos (a b : R.positive) (m : ℤ)
    (h : (2 : ℂ) • a.val = (m : ℂ) • b.val) : 0 < m := by
  by_contra hle
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) := ⟨(-m).toNat, by omega⟩
  rw [two_smul, Int.cast_neg, Int.cast_natCast, neg_smul, Nat.cast_smul_eq_nsmul] at h
  apply R.positive_sum_ne_zero (a.val :: a.val :: List.replicate k b.val) _ (by simp)
  · simp only [List.sum_cons, List.sum_replicate, ← add_assoc, h, neg_add_cancel]
  · intro i hi
    simp only [List.mem_cons, List.mem_replicate] at hi
    rcases hi with rfl | rfl | ⟨_, rfl⟩
    · exact a.prop
    · exact a.prop
    · exact b.prop

theorem product_ne_of_ne (a b : R.positive) (hne : a ≠ b) :
    a.val (R.coroot b.val) * b.val (R.coroot a.val) ≠ 4 := by
  intro h
  have he := R.product_four a b h
  have he' := R.product_four b a ((mul_comm _ _).trans h)
  obtain ⟨m, hm⟩ := R.root_integer a b
  obtain ⟨n, hn⟩ := R.root_integer b a
  rw [hm] at he
  rw [hn] at he'
  rw [hm, hn] at h
  have hmn : m * n = 4 := by exact_mod_cast h
  have hp := R.proportional_pos a b m he
  have hq := R.proportional_pos b a n he'
  by_cases hm1 : m = 1
  · rw [hm1, Int.cast_one, one_smul, two_smul] at he
    exact R.no_double a (he.symm ▸ b.prop)
  by_cases hn1 : n = 1
  · rw [hn1, Int.cast_one, one_smul, two_smul] at he'
    exact R.no_double b (he'.symm ▸ a.prop)
  have hm2 : m = 2 := by
    have hu : m * 2 ≤ m * n := mul_le_mul_of_nonneg_left (by omega) hp.le
    omega
  rw [hm2, Int.cast_ofNat] at he
  apply hne
  apply Subtype.ext
  apply sub_eq_zero.mp
  have hu : (2 : ℂ) • (a.val - b.val) = 0 := by rw [smul_sub, he, sub_self]
  exact (smul_eq_zero.mp hu).resolve_left (by norm_num)

end BMSZ.Counting.Continuation.AV.Flag.Roots
