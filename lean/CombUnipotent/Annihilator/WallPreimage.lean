import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Count

/-! # Every wall label has a contributing regular lift
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Translation
open scoped Classical

variable {I W : Type} (p q : W → I) (s t : W → List I) (a : I → List I)

theorem active_preimage (ht : ∀ w, q w ∈ t w)
    (hs : ∀ w i, i ∈ s w → ∃ u, p u = i)
    (ha : ∀ w, ((s w).flatMap a).Perm (t w))
    (hd : ∀ w, a (p w) = [] ∨ a (p w) = [q w]) (v : W) :
  ∃ u, q u = q v ∧ a (p u) = [q u] := by
  have hmem : q v ∈ (s v).flatMap a := (ha v).mem_iff.mpr (ht v)
  rw [List.mem_flatMap] at hmem
  rcases hmem with ⟨i, hi, hqi⟩
  obtain ⟨u, hu⟩ := hs v i hi
  rcases hd u with h | h
  · rw [← hu, h] at hqi
    simp at hqi
  · refine ⟨u, ?_, h⟩
    rw [← hu, h] at hqi
    have hqv : q v = q u := by simpa using hqi
    exact hqv.symm

end BMSZ.Counting.Continuation.AV.Translation
