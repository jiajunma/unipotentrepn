import CombUnipotent.Annihilator.PairingLength
import CombUnipotent.Annihilator.RootSeparation

/-! # An acute pair of distinct positive roots has a Cartan integer one
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

theorem acute_unit (a b : R.positive) (hne : b ≠ a)
    (hp : 0 < (b.val (R.coroot a.val)).re) :
    b.val (R.coroot a.val) = 1 ∨ a.val (R.coroot b.val) = 1 := by
  letI := R.finite_weyl
  letI := Fintype.ofFinite R.weyl
  obtain ⟨m,hm⟩ := R.root_integer b a
  obtain ⟨n,hn⟩ := R.root_integer a b
  have he := R.pairing_reflect b.val a m hm
  have hf := R.pairing_reflect a.val b n hn
  rw [R.pairing_comm a.val] at hf
  have ha := R.pairing_pos a
  have hb := R.pairing_pos b
  rw [hm,Complex.intCast_re] at hp
  have hmp : 0 < m := by exact_mod_cast hp
  have hnp : 0 < n := by
    by_contra! h
    have h' := mul_nonpos_of_nonpos_of_nonneg (show (n : ℝ) ≤ 0 by exact_mod_cast h) hb.le
    linarith [mul_pos hp ha]
  by_cases hm1 : m = 1
  · left; rw [hm,hm1,Int.cast_one]
  by_cases hn1 : n = 1
  · right; rw [hn,hn1,Int.cast_one]
  have hs : 0 ≤ R.pairing (a.val - b.val) (a.val - b.val) := by
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  rw [R.pairing_square] at hs
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hma := mul_le_mul_of_nonneg_right hm2 ha.le
  have hnb := mul_le_mul_of_nonneg_right hn2 hb.le
  have hm' : (m : ℝ) = 2 := by
    apply le_antisymm _ hm2
    by_contra! h
    linarith [mul_lt_mul_of_pos_right h ha]
  have hn' : (n : ℝ) = 2 := by
    apply le_antisymm _ hn2
    by_contra! h
    linarith [mul_lt_mul_of_pos_right h hb]
  exfalso
  apply R.product_ne_of_ne b a hne
  rw [hm,hn,show m = 2 by exact_mod_cast hm',show n = 2 by exact_mod_cast hn']
  norm_num

end BMSZ.Counting.Continuation.AV.Flag.Roots
