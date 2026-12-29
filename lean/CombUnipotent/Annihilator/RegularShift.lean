import CombUnipotent.Annihilator.ReflectionSum
import CombUnipotent.Annihilator.PositiveSum

/-! # Strict coroot pairings and regular dominant translations -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

theorem positive_sum_mem : (∑ b ∈ R.positive, b) ∈ R.rootLattice :=
  R.rootLattice.sum_mem fun _ hb ↦ AddSubgroup.subset_closure hb

/-- The sum of all positive roots pairs positively with every positive
coroot, with no choice of a real form of the Cartan. -/
theorem positive_sum_pair (a : R.positive) :
    1 ≤ ((∑ b ∈ R.positive, b) (R.coroot a.val)).re := by
  obtain ⟨m, hm⟩ := R.lattice_integer R.positive_sum_mem a.val a.prop
  have hp : 1 ≤ m := by
    by_contra h
    obtain ⟨k, hk⟩ : ∃ k : ℕ, m = -(k : ℤ) := ⟨(-m).toNat, by omega⟩
    let s := R.positive.filter (fun b ↦ -R.reflect a b ∈ R.positive)
    have ha : a.val ∈ s := by
      apply Finset.mem_filter.mpr
      refine ⟨a.prop, ?_⟩
      rw [R.reflect_apply, R.pair _ a.prop, two_smul,
        show a.val - (a.val + a.val) = -a.val by abel, neg_neg]
      exact a.prop
    have hr := R.reflection_sum a
    rw [R.reflect_apply, sub_sub_cancel, hm, hk, Int.cast_neg, Int.cast_natCast,
      neg_smul, Nat.cast_smul_eq_nsmul] at hr
    let t := s.toList ++ s.toList ++ List.replicate k a.val
    have ht (b : B.Weight) (hb : b ∈ t) : b ∈ R.positive := by
      simp only [t, List.mem_append, Finset.mem_toList, List.mem_replicate] at hb
      rcases hb with (hb|hb)|⟨_, rfl⟩
      · exact (Finset.mem_filter.mp hb).1
      · exact (Finset.mem_filter.mp hb).1
      · exact a.prop
    have hne : t ≠ [] := List.ne_nil_of_mem (a := a.val) (by simp [t, ha])
    apply R.positive_sum_ne_zero t ht hne
    unfold t
    rw [List.sum_append, List.sum_append, List.sum_replicate,
      Finset.sum_toList, ← two_smul ℕ]
    rw [← hr, neg_add_cancel]
  rw [hm, Complex.intCast_re]
  exact_mod_cast hp

theorem positive_sum_regular : R.RegularWeight (∑ b ∈ R.positive, b) := by
  intro a ha h
  have hp := R.positive_sum_pair ⟨a, ha⟩
  norm_num [h] at hp

/-- A single multiple of the sum works for the entire finite system,
including the empty system. Only real parts are bounded. -/
theorem regular_dominant_shift (lam : B.Weight) : ∃ q ∈ R.rootLattice,
    R.RegularWeight (lam + q) ∧ R.DominantWeight (lam + q) := by
  choose k hk using fun a : R.positive ↦ exists_nat_gt (-(lam (R.coroot a.val)).re)
  let n := ∑ a : R.positive, k a
  let q := n • ∑ b ∈ R.positive, b
  have hs (a : R.positive) : 0 < ((lam + q) (R.coroot a.val)).re := by
    have hkn : k a ≤ n := Finset.single_le_sum (f := k)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
    have hb : (k a : ℝ) ≤ n := by exact_mod_cast hkn
    have hm := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) n) (R.positive_sum_pair a)
    simp only [q, LinearMap.add_apply, LinearMap.smul_apply, nsmul_eq_mul,
      Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
      sub_zero]
    linarith [hk a]
  refine ⟨q, R.rootLattice.nsmul_mem R.positive_sum_mem n, ?_, ?_⟩
  · intro a ha h
    have hp := hs ⟨a, ha⟩
    simp [h] at hp
  · intro a ha m h
    have hp : 0 < ((lam + q) (R.coroot a)).re := hs ⟨a, ha⟩
    rw [h, Complex.neg_re, Complex.add_re, Complex.natCast_re, Complex.one_re] at hp
    linarith [Nat.cast_nonneg (α := ℝ) m]

end BMSZ.Counting.Continuation.AV.Flag.Roots
