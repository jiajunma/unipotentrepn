import CombUnipotent.Annihilator.HighestBasis
import CombUnipotent.Annihilator.WeightLinkage
import CombUnipotent.Annihilator.PositiveCone

/-! # Weight bounds for nonzero weight vectors in a highest quotient
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module
open scoped Classical

open BMSZ.Counting.Continuation.Wall BMSZ.Theory

theorem mean_lower {I : Type*} [Fintype I] (f : I → ℝ) (M : ℝ) (h : ∀ i, f i ≤ M) (hz : ∑ i, f i = 0) (i : I) :
  M - (Fintype.card I : ℝ) * M ≤ f i := by
  have hsum : M - f i ≤ ∑ j : I, (M - f j) :=
    Finset.single_le_sum (f := fun j : I => M - f j)
      (fun j _ => sub_nonneg.mpr (h j)) (Finset.mem_univ i)
  rw [Finset.sum_sub_distrib, hz, sub_zero, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hsum
  exact sub_le_comm.mp hsum

end BMSZ.Counting.Continuation.AV.Flag.Roots
