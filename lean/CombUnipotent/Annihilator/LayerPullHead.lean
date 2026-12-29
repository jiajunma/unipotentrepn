import Mathlib.Data.List.Perm.Basic

/-! # Separate the head from a proper subrow
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Composition
open scoped Classical

theorem subrow_pivot {I : Type} {l m t : List I} {i : I} (h : l.Perm (t ++ m))
  (hl : i ∈ l) (hm : i ∉ m) :
  ∃ s : List I, l.Perm (i :: (s ++ m)) := by
  have ht : i ∈ t := (List.mem_append.mp (h.mem_iff.mp hl)).resolve_right hm
  obtain ⟨a, b, hta⟩ := List.append_of_mem ht
  subst t
  refine ⟨a ++ b, h.trans ?_⟩
  exact (List.perm_middle : List.Perm (a ++ i :: b) (i :: (a ++ b))).append_right m

end BMSZ.Counting.Continuation.AV.Composition
