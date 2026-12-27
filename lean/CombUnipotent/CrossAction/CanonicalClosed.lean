import CombUnipotent.CrossAction.CanonicalRestriction

/-! # A reciprocal root table has no incoming terms from the complement -/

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

namespace Simple

omit [Fintype A] [Fintype B] in
theorem Near.image {r : Simple A} {j : B} (h : Near j (map m r)) : j ∈ Set.range m := by
  cases r <;> simp only [map,Near] at h
  · exact ⟨_,h.symm⟩
  · exact ⟨_,h.symm⟩
  all_goals rcases h with h|h <;> exact ⟨_,h.symm⟩

variable {R : I → A → Simple A} {S : I → B → Simple B}

omit [Fintype A] [Fintype B] in
theorem closed (same : ∀ s i, map m (R s i) = S s (m i))
    (recip : ∀ s j, Reciprocal (S s) j) : Closed m (matrix R) (matrix S) where
  columns s i := by rw [matrix,mapped,same,matrix]
  incoming s j hj i := by
    by_contra h
    have e := row (recip s) h (fun he ↦ hj ⟨_,he.symm⟩)
    rw [← same] at e
    exact hj e.image

theorem rigidity {d : B → ℕ}
    (same : ∀ s i, map m (R s i) = S s (m i))
    (recip : ∀ s j, Reciprocal (S s) j)
    (rank : ∀ x y, t.rank (m x) ≤ t.rank (m y) → b.rank x ≤ b.rank y)
    (p : Recursive (Function.Embedding.refl B) t t (matrix S) (matrix S) d)
    (l : ∀ s, b.SelfDual (matrix R s)) (r : ∀ s, t.SelfDual (matrix S s)) :
    Preserves m b t :=
  (closed same recip).rigidity rank p l r

end Simple

end Canonical

end BMSZ.Counting.CrossAction
