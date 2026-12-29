import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Count

/-! # An inclusion between rows with the same translation kills the extra head
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Translation
open scoped Classical

variable {I W : Type} (p : W → I) (s t : W → List I) (a : I → List I)

theorem kill_head
    (ha : ∀ w, ((s w).flatMap a).Perm (t w)) (u v : W) (he : t u = t v)
    (l : List I) (h : (s u).Perm (p u :: (l ++ s v))) :
  a (p u) = [] := by
  have hu := (ha u).length_eq
  have hv := (ha v).length_eq
  rw [he] at hu
  have hh := (h.flatMap_right a).length_eq
  rw [List.flatMap_cons, List.flatMap_append, List.length_append,
    List.length_append] at hh
  apply List.eq_nil_of_length_eq_zero
  omega

end BMSZ.Counting.Continuation.AV.Translation
