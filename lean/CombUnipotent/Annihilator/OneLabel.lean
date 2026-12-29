import CombUnipotent.Annihilator.SeriesCharacters

/-! # Detecting a single label in a genuine class
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Translation
open Module Wall
open scoped Classical

variable {I : Type}

theorem pure_class {i : I} {l : List I} (n : ℕ) (h : classOf l = n • irrBasis I i) :
  ∀ j ∈ l, j = i := by
  have hrep : classOf (List.replicate n i) = n • irrBasis I i := by
    simp [classOf, List.map_replicate, List.sum_replicate]
  have hclass : classOf l = classOf (List.replicate n i) := h.trans hrep.symm
  intro j hj
  exact (List.mem_replicate.mp ((class_perm hclass).mem_iff.mp hj)).2

end BMSZ.Counting.Continuation.AV.Translation
