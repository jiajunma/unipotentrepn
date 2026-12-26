import CombUnipotent.Specht.OrthogonalTerm
import CombUnipotent.CountingProof.Count

/-! # The split zero orbit tests the entire sum in Proposition 8.2 -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

namespace TypeD

/-- For $p=q=n$, the two constraints force $r=s$ and determine $d$. -/
def terms (prime : Bool) (n t r : ℕ) :=
  if 2*t+2*r ≤ n then
    ∑ c ∈ range (n-2*t-2*r+1), term prime t r r c (n-2*t-2*r-c)
  else 0

def total (prime : Bool) (n : ℕ) :=
  ∑ t ∈ range (n+1), ∑ r ∈ range (n+1), terms prime n t r

variable (prime : Bool) {n : ℕ} (hn : 0 < n)
include hn

theorem terms_eq (t r : ℕ) :
    terms prime n t r =
      if t = 0 ∧ r ≤ 1 ∧ 2*r ≤ n then
        n-2*r+1 + (if prime = true ∧ r = 0 then 1 else 0)
      else 0 := by
  unfold terms
  split
  next he =>
    have hh (c : ℕ) (hc : c ∈ range (n-2*t-2*r+1)) :
        term prime t r r c (n-2*t-2*r-c) =
          (if t = 0 ∧ r ≤ 1 then 1 else 0) +
          if prime = true ∧ t = 0 ∧ r = 0 ∧ c = n-2*t-2*r then 1 else 0 := by
      rw [mem_range] at hc
      rw [test _ _ _ _ _ _ (by omega)]
      have hd : n-2*t-2*r-c = 0 ↔ c = n-2*t-2*r := by omega
      simp [hd]
    rw [sum_congr rfl hh,sum_add_distrib]
    by_cases ht : t = 0
    · subst t
      by_cases hr : r = 0
      · subst r
        cases prime <;> simp
      have he' : 2*r ≤ n := by omega
      by_cases h : r ≤ 1 <;> simp [hr,h,he']
    simp [ht]
  next => split_ifs <;> omega

theorem total_eq :
    total prime n = 2*n + if prime then 1 else 0 := by
  unfold total
  rw [sum_eq_single 0]
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [sum_range_succ',sum_range_succ']
    have hz : ∑ i ∈ range m, terms prime (m+1) 0 (i+1+1) = 0 := by
      apply sum_eq_zero
      intro i _
      rw [terms_eq _ hn,ite_eq_right (by omega)]
    rw [hz,zero_add,terms_eq _ hn,terms_eq _ hn]
    cases prime <;> simp <;> split_ifs <;> omega
  · intro t _ ht
    apply sum_eq_zero
    intro r _
    simp [terms_eq _ hn,ht]
  · simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
omit hn in
theorem rank_four :
    total true 4 = 9 ∧ total false 4 = 8 ∧
    count? [1,1,1,1,1,1,1,1] .D (4,4) = some (total false 4) := by
  rw [total_eq _ (by decide : 0 < 4),total_eq _ (by decide : 0 < 4)]
  decide +kernel

end TypeD

end BMSZ.Counting.Wreath
