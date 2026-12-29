import Mathlib.Data.List.Perm.Basic

/-! # Move a skipped layer to the complement
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Composition
open scoped Classical

theorem subrow_layer {I : Type} {l m t : List I} (h : l.Perm (t ++ m)) (i : I) :
  (l ++ [i]).Perm ((t ++ [i]) ++ m) := by
  refine (h.append_right [i]).trans ?_
  simpa only [List.append_assoc] using
    (List.Perm.append_left t (List.perm_append_comm :
      (m ++ [i]).Perm ([i] ++ m)))

end BMSZ.Counting.Continuation.AV.Composition
