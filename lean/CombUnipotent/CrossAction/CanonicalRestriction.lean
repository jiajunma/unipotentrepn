import CombUnipotent.CrossAction.CanonicalProjection

/-! # Reduction to the single recursion on the full target root table -/

noncomputable section

namespace BMSZ.Counting.CrossAction
open Module Finset
open scoped Classical TensorProduct LaurentPolynomial

namespace Canonical

open LaurentPolynomial (invert)
open Table

variable {A B I : Type} [Fintype A] [Fintype B]
    {H : I → A → A → Ring} {K : I → B → B → Ring}
    {m : A ↪ B} {b : Table A} {t : Table B}

variable {d : B → ℕ} {i : A} {j : B}

theorem Closed.restrict_clear (h : Closed m H K)
    (rank : ∀ x y, t.rank (m x) ≤ t.rank (m y) → b.rank x ≤ b.rank y)
    (p : Cleared (Function.Embedding.refl B) t t K K d (m i) j) :
    Cleared m b t H K (d ∘ m) i j := by
  induction p with
  | length test =>
    refine .length ⟨?_,test.2⟩
    rintro z rfl
    exact rank _ _ test.2
  | @row j s c rel pivot _ ih =>
    have e := h.restrict_reached rel
    change Reached H _ (restrict m (K s (m i)) - c • restrict m (seed (m i))) at e
    rw [h.restrict_column,restrict_seed] at e
    exact .row s c e pivot ih

/-- The hard recursion test can be made on the target table alone.
For a proper inclusion we also check incoming generator entries. -/
theorem Closed.restrict_recursion (h : Closed m H K)
    (rank : ∀ x y, t.rank (m x) ≤ t.rank (m y) → b.rank x ≤ b.rank y)
    (p : Recursive (Function.Embedding.refl B) t t K K d) :
    Recursive m b t H K (d ∘ m) := by
  intro i
  rcases p (m i) with a|a
  · have e := h.restrict_reached a
    rw [restrict_seed] at e
    exact Or.inl e
  exact Or.inr fun j ↦ h.restrict_clear rank (a j)

theorem Closed.rigidity (h : Closed m H K)
    (rank : ∀ x y, t.rank (m x) ≤ t.rank (m y) → b.rank x ≤ b.rank y)
    (p : Recursive (Function.Embedding.refl B) t t K K d)
    (l : ∀ s, b.SelfDual (H s)) (r : ∀ s, t.SelfDual (K s)) :
    Preserves m b t :=
  (h.restrict_recursion rank p).preserves ⟨h.columns,l,r⟩

end Canonical

end BMSZ.Counting.CrossAction
