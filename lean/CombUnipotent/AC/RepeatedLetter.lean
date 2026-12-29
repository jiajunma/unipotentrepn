import CombUnipotent.AC.CommutatorSwap

/-! # A repeated letter bounds the length needed to test every iterated commutator -/

noncomputable section
namespace BMSZ.AC.Growth
open Module Counting.Continuation AV AV.IterDegree
open scoped Classical

variable {R ι : Type} [Ring R] [Algebra ℂ R] {f : ι → R}

variable {r : ℕ}

theorem total_counts (l : List (Fin r)) :
    ∑ i, l.count i = l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have he (j : Fin r) : (i :: l).count j = l.count j + if i = j then 1 else 0 := by
      by_cases h : i = j
      · subst i; simp
      simp [List.count_cons_of_ne h,h]
    simp only [he,Finset.sum_add_distrib,ih,List.length_cons]
    simp

theorem frequent (l : List (Fin r)) {m : ℕ} (h : r * m < l.length) :
    ∃ i, m < l.count i := by
  by_contra! hn
  have he : ∑ i, l.count i ≤ ∑ _i : Fin r, m :=
    Finset.sum_le_sum (fun i _ ↦ hn i)
  rw [total_counts,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at he
  exact h.not_ge he

theorem collect (l : List (Fin r)) (i : Fin r) :
    ∃ v : List (Fin r), l.Perm (List.replicate (l.count i) i ++ v) := by
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons a l ih =>
    obtain ⟨v,hv⟩ := ih
    by_cases ha : a = i
    · subst a
      exact ⟨v,by rw [List.count_cons_self,List.replicate_succ,List.cons_append]
                  exact hv.cons i⟩
    refine ⟨a::v,?_⟩
    rw [List.count_cons_of_ne ha]
    exact (hv.cons a).trans List.perm_middle.symm

omit [Algebra ℂ R] in
theorem constant_iter (f : ι → R) (i : ι) (u : R) (n : ℕ) :
    iter f u (List.replicate n i) = iter (fun _ : Unit ↦ f i) u (List.replicate n ()) := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,List.replicate_succ,iter,iter]; exact ih _

theorem reduce_length {g : Fin r → R} (hg : bracketed g) (u : R)
    (W : Submodule ℂ R) (m : ℕ)
    (hn : ∀ i, Bound (fun _ : Unit ↦ g i) u m)
    (h : ∀ l : List (Fin r), l.length ≤ r*m → iter g u l ∈ W) :
    ∀ l : List (Fin r), iter g u l ∈ W := by
  suffices ∀ n, ∀ l : List (Fin r), l.length = n → iter g u l ∈ W from
    fun l ↦ this _ _ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro l hl
    by_cases hs : l.length ≤ r*m
    · exact h l hs
    obtain ⟨i,hi⟩ := frequent l (lt_of_not_ge hs)
    obtain ⟨v,hv⟩ := collect l i
    refine (perm hg u W hv [] (fun w hw ↦ ih _ (hl ▸ hw) w rfl)).mpr ?_
    have hz := hn i (List.replicate (l.count i) ()) (by rw [List.length_replicate]; exact hi)
    rw [List.nil_append,iter_append,constant_iter,hz,IterDegree.zero]
    exact W.zero_mem

end BMSZ.AC.Growth
