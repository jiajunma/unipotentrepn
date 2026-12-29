import Mathlib.Data.List.Perm.Basic

/-! # Support of simple images under translation in both directions
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Translation
open scoped Classical

theorem lift_support {I W : Type} (p q : W → I) (t : W → List I) (a b : I → List I)
    (hb : ∀ w, p w ∈ (t w).flatMap b)
    (ht : ∀ w i, i ∈ t w → ∃ u, q u = i)
    (hd : ∀ w j, j ∈ (b (q w)).flatMap a → j = q w)
    (u : W) {j : I} (hj : j ∈ a (p u)) :
  ∃ w, q w = j ∧ j ∈ t u ∧ p u ∈ b j := by
  rcases List.mem_flatMap.mp (hb u) with ⟨i, hi, hpi⟩
  obtain ⟨w, hw⟩ := ht u i hi
  have hdj : j = q w := hd w j (by
    rw [hw]
    exact List.mem_flatMap.mpr ⟨p u, hpi, hj⟩)
  refine ⟨w, hdj.symm, ?_, ?_⟩
  · rw [hdj, hw]
    exact hi
  · rw [hdj, hw]
    exact hpi

end BMSZ.Counting.Continuation.AV.Translation
