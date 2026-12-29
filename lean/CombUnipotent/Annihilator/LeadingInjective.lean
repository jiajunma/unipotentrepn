import CombUnipotent.Annihilator.LeadingMultiset
import CombUnipotent.Annihilator.LeadingSummand
import CombUnipotent.Annihilator.LeadingCoefficient
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Algebra.Module.LinearMap.End

/-! # No nonzero vector is killed by a nonzero leading polynomial
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Word
open Module
open scoped Classical

variable {I X : Type} [AddCommGroup X] [Module ℂ X]

theorem leading_independent (b : Basis (Multiset I) ℂ X) (u : Multiset I → End ℂ X)
    (h : ∀ r s t : Multiset I, s.card + t.card ≤ r.card →
      b.coord r (u s (b t)) = if s+t = r then 1 else 0)
    (x : X) (hx : x ≠ 0) : LinearIndependent ℂ (fun s ↦ u s x) := by
  have : UniqueSums (Multiset I) := unique_multiset
  apply linearIndependent_iff'.mpr
  intro S f hf i hi
  by_contra hn
  let s := S.filter (fun j ↦ f j ≠ 0)
  let t := (b.repr x).support
  have hs : s.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi,hn⟩⟩
  have ht : t.Nonempty := by
    by_contra h0
    apply hx
    apply b.repr.injective
    rw [map_zero]
    exact Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp h0)
  obtain ⟨a,ha,c,hc,hu,hd⟩ := top_summand Multiset.card Multiset.card_add s t hs ht
  have hz : ∑ j ∈ s, f j • u j x = 0 := by
    refine Eq.trans (Finset.sum_subset (Finset.filter_subset _ _) ?_) hf
    intro j hj hj'
    have : f j = 0 := by
      by_contra hne
      exact hj' (Finset.mem_filter.mpr ⟨hj,hne⟩)
    rw [this, zero_smul]
  have hr : ∑ j ∈ t, b.repr x j • b j = x := b.linearCombination_repr x
  have coeff (j) (hj : j ∈ s) : b.coord (a+c) (f j • u j x) =
      ∑ k ∈ t, f j * (b.repr x k * (if j+k = a+c then 1 else 0)) := by
    conv_lhs => rw [← hr]
    rw [map_smul, map_sum, map_sum, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [map_smul, map_smul, smul_eq_mul, h _ _ _ (by rw [← Multiset.card_add]; exact hd j hj k hk)]
  have he := congrArg (b.coord (a+c)) hz
  rw [map_sum, map_zero, Finset.sum_congr rfl coeff] at he
  have hm : f a * b.repr x c = 0 := by
    refine (unique_coefficient f (b.repr x) ha hc hu).symm.trans (Eq.trans ?_ he)
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases e : i+j = a+c <;> simp only [e, if_true, if_false]
  exact mul_ne_zero (Finset.mem_filter.mp ha).2 (Finsupp.mem_support_iff.mp hc) hm

end BMSZ.Counting.Continuation.AV.Word
