import CombUnipotent.Annihilator.WallLiftSupport

/-! # Translation to the wall on a simple under a separation hypothesis
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Translation
open scoped Classical

theorem one_or_none {I : Type} (s : List I) (a : I → List I) (i j : I) (h : i ∈ s)
    (hj : (s.flatMap a).count j = 1) (he : ∀ x ∈ a i, x = j) :
  a i = [] ∨ a i = [j] := by
  obtain ⟨l, r, rfl⟩ := List.append_of_mem h
  have hc : (a i).count j ≤ 1 := by
    simp only [List.flatMap_append, List.flatMap_cons, List.count_append] at hj
    omega
  have aux : ∀ u : List I, (∀ x ∈ u, x = j) → u.count j ≤ 1 → u = [] ∨ u = [j] := by
    intro u hu hc'
    cases u with
    | nil => exact Or.inl rfl
    | cons x xs =>
      have hx : x = j := hu x (by simp)
      subst x
      cases xs with
      | nil => exact Or.inr rfl
      | cons y ys =>
        exfalso
        have hy : y = j := hu y (by simp)
        subst y
        simp [List.count_cons] at hc' <;> omega
  exact aux (a i) he hc

end BMSZ.Counting.Continuation.AV.Translation
