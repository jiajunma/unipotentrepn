import CombUnipotent.Annihilator.Multiplicities

/-! # Cyclic sums fixed by a Weyl element
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

theorem cyclic_sum_fixed (g : R.weyl) (x : B.Weight) (n : ℕ) (h : g ^ n = 1) :
  g.val (∑ i ∈ Finset.range n, (g ^ i).val x) = ∑ i ∈ Finset.range n, (g ^ i).val x := by
  classical
  let f : ℕ → B.Weight := fun i ↦ (g ^ i).val x
  change g.val (∑ i ∈ Finset.range n, f i) = ∑ i ∈ Finset.range n, f i
  have hmap : g.val (∑ i ∈ Finset.range n, f i) =
      ∑ i ∈ Finset.range n, f (i + 1) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    change g.val ((g ^ i).val x) = (g ^ (i + 1)).val x
    rw [pow_succ']
    rfl
  rw [hmap]
  have hfn : f n = f 0 := by
    change (g ^ n).val x = (g ^ 0).val x
    rw [h, pow_zero]
  have hcancel :
      (∑ i ∈ Finset.range n, f i) + f n =
        (∑ i ∈ Finset.range n, f (i + 1)) + f 0 := by
    calc
      (∑ i ∈ Finset.range n, f i) + f n =
          ∑ i ∈ Finset.range (n + 1), f i :=
        (Finset.sum_range_succ f n).symm
      _ = (∑ i ∈ Finset.range n, f (i + 1)) + f 0 := by
        simpa [add_comm] using (Finset.sum_range_succ' f n)
  rw [hfn] at hcancel
  exact (add_right_cancel hcancel).symm

end BMSZ.Counting.Continuation.AV.Flag.Roots
