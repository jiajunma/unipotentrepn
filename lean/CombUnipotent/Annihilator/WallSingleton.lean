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

theorem of_separation {I W : Type} (p q : W → I) (s t : W → List I) (a b : I → List I)
    (hb : ∀ w, p w ∈ (t w).flatMap b)
    (hs : ∀ w, p w ∈ s w)
    (ht : ∀ w i, i ∈ t w → ∃ u, q u = i)
    (ha : ∀ w, ((s w).flatMap a).Perm (t w))
    (hd : ∀ w j, j ∈ (b (q w)).flatMap a → j = q w)
    (hf : ∀ w i, i ∈ (t w).flatMap b → ∃ v, q v = q w ∧ i ∈ s v)
    (htop : ∀ w, q w ∈ t w) (hcount : ∀ w, (t w).count (q w) = 1)
    (hsep : ∀ u v, p u ∈ s v → q v ∈ t u → q v = q u)
    (u : W) : a (p u) = [] ∨ a (p u) = [q u] := by
  apply one_or_none (s u) _ _ _ (hs u)
  · exact ((ha u).count_eq (q u)).trans (hcount u)
  intro j hj
  obtain ⟨w, hw, ht', hb'⟩ := lift_support p q t a b hb ht hd u hj
  obtain ⟨v, hv, hi⟩ := back_support q s t b htop hf w hw hb'
  subst j
  rw [← hv] at ht' ⊢
  exact hsep u v hi ht'

end BMSZ.Counting.Continuation.AV.Translation
