import CombUnipotent.Annihilator.ClassExpansion

/-! # The class of a list of factor lists
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Translation
open Module Wall
open scoped Classical

variable {I J : Type}

theorem class_flat (l : List J) (f : J → List I) :
  classOf (l.flatMap f) = (l.map (fun i ↦ classOf (f i))).sum := by
  induction l with
  | nil => simp [classOf]
  | cons a l ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons, classOf,
      List.map_append, List.sum_append] at ih ⊢
    rw [ih]

end BMSZ.Counting.Continuation.AV.Translation
