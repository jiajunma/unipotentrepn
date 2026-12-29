import CombUnipotent.Annihilator.PositiveClass

/-! # A triangular family fixes the simple labels of a cone -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Genuine
open Module
open scoped Classical

variable {I V : Type} [AddCommGroup V] [Module ℂ V]
  (A B : Basis I ℂ V) (h : ∀ i, Genuine B (A i)) (g : ∀ i, Genuine A (B i))

include h g in
theorem same_coordinate {i j : I} (he : A i = B j) : A.coord i = B.coord j := by
  apply A.ext
  intro k
  obtain ⟨l,hl⟩ := simple A B h g k
  have e : k = i ↔ l = j := by
    rw [← A.injective.eq_iff,← B.injective.eq_iff,hl,he]
  rw [Basis.coord_apply,Basis.coord_apply,Basis.repr_self_apply,hl,Basis.repr_self_apply]
  simp only [e]

include h g in
/-- Positive changes of basis preserve all labels if each standard vector
has a nonzero head in the first basis and is triangular in the second. -/
theorem same_basis [Finite I] (L : I → V) (head : ∀ i, A.coord i (L i) ≠ 0)
    (r : I → ℕ) (tri : ∀ i j, B.coord j (L i) ≠ 0 → i = j ∨ r i < r j) :
    A = B := by
  obtain ⟨m,hm⟩ := (Set.finite_range r).bddAbove
  have step (n : ℕ) (i : I) (hn : m < n + r i) : A i = B i := by
    induction n generalizing i with
    | zero =>
      have := hm (Set.mem_range_self i)
      omega
    | succ n ih =>
      obtain ⟨j,hj⟩ := simple A B h g i
      have he := head i
      rw [same_coordinate A B h g hj] at he
      rcases tri i j he with rfl | lt
      · exact hj
      have eq := A.injective (hj.trans (ih j (by omega)).symm)
      exact (lt.ne (congrArg r eq)).elim
  exact DFunLike.ext _ _ fun i ↦ step (m+1) i (by omega)

end BMSZ.Counting.Continuation.AV.Genuine
