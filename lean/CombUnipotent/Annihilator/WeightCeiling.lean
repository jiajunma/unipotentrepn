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

variable {D : LieData} {B : Flag D} (R : B.Roots)

theorem weight_ceiling (h : R.Lowered) {δ : B.Weight} {M : Fibre D.U} (hq : R.IsSimpleQuotient (δ + R.rho) M) {H : B.h} (hH : ∀ a : R.positive, 1 ≤ (a.val H).re) {μ : B.Weight} {x : M.V} (hx : x ∈ B.spaceAt M μ) (hn : x ≠ 0) :
  (μ H).re ≤ (δ H).re := by
  rcases hq with ⟨_, v, _, hr, hc⟩
  obtain ⟨m, hm⟩ := R.weight_le h (ν := δ + R.rho) (M := M) (v := v)
    ⟨hr, hc⟩ (μ := μ + R.rho) (x := x)
    (by simpa only [add_sub_cancel_right] using hx) hn
  rw [add_sub_add_right_eq_sub] at hm
  have hnon : 0 ≤ (R.total m H).re := by
    rw [R.total_re m H]
    exact Finset.sum_nonneg fun a _ =>
      mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (hH a))
  rw [← hm, LinearMap.sub_apply, Complex.sub_re] at hnon
  exact sub_nonneg.mp hnon

end BMSZ.Counting.Continuation.AV.Flag.Roots
