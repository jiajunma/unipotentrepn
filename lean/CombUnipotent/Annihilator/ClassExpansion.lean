import CombUnipotent.Annihilator.Blocks

/-! # Substitution and counting in lists of composition factors
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Translation
open Module Wall
open scoped Classical

variable {I : Type}

theorem map_class (E : Module.End ℂ (KGroup I)) (f : I → List I)
    (h : ∀ i, E (irrBasis I i) = classOf (f i)) (l : List I) :
  E (classOf l) = classOf (l.flatMap f) := by
  unfold classOf at h ⊢
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, map_add, h, ih,
      List.flatMap_cons, List.map_append, List.sum_append]

theorem flat_count (l : List I) (f : I → List I) (i j : I)
    (h : ∀ k ∈ l, (f k).count j = if k = i then 1 else 0) :
  (l.flatMap f).count j = l.count i := by
  induction l with
  | nil => simp
  | cons k t ih =>
    rw [List.flatMap_cons, List.count_append, h k (by simp),
      ih (fun a ha ↦ h a (List.mem_cons_of_mem k ha))]
    by_cases hk : k = i
    · subst k
      simp [List.count_cons, Nat.add_comm]
    · simp [List.count_cons, beq_iff_eq, hk, Ne.symm hk]

end BMSZ.Counting.Continuation.AV.Translation
