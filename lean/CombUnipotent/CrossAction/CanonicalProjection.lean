import CombUnipotent.CrossAction.CanonicalCertified

/-! # Project a full standard-module recursion to an invariant set of parameters -/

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

/-- A closed set of standard labels in both directions. This includes
an index-two summand, without choosing a representative in its mate. -/
structure Closed (m : A ↪ B) (H : I → A → A → Ring) (K : I → B → B → Ring) : Prop where
  columns : ∀ s i, place m (H s i) = K s (m i)
  incoming : ∀ s j, j ∉ Set.range m → ∀ i, K s j (m i) = 0

def restrict (m : A ↪ B) (x : B → Ring) (i : A) := x (m i)

omit [Fintype A] [Fintype B] in
theorem restrict_seed (m : A ↪ B) (i : A) : restrict m (seed (m i)) = seed i := by
  ext k : 1
  simp [restrict,seed]

omit [Fintype A] [Fintype B] in
theorem restrict_off (m : A ↪ B) {j : B} (hj : j ∉ Set.range m) :
    restrict m (seed j) = 0 := by
  ext i : 1
  exact ite_eq_right fun e ↦ hj ⟨i,e.symm⟩

theorem Closed.pull (h : Closed m H K) (s : I) (x : B → Ring) :
    restrict m (act (K s) x) = act (H s) (restrict m x) := by
  ext i : 1
  symm
  exact Fintype.sum_of_injective m m.injective _ _
    (fun j hj ↦ mul_eq_zero_of_right _ (h.incoming s j hj i))
    (fun k ↦ by simp only [← h.columns,placed,restrict])

theorem Closed.restrict_reached (h : Closed m H K) {V : Set B}
    {x : B → Ring} (u : Reached K V x) : Reached H (m ⁻¹' V) (restrict m x) := by
  induction u with
  | zero => exact .zero
  | start j hj =>
    by_cases e : j ∈ Set.range m
    · obtain ⟨i,rfl⟩ := e
      rw [restrict_seed]
      exact .start i hj
    rw [restrict_off _ e]
    exact .zero
  | add _ _ f g => exact .add f g
  | scale c _ f => exact .scale c f
  | cancel c hc _ f => exact .cancel c hc f
  | move s _ f => rw [h.pull]; exact .move _ f

omit [Fintype A] [Fintype B] in
theorem Closed.restrict_column (h : Closed m H K) (s : I) (i : A) :
    restrict m (K s (m i)) = H s i := by
  ext j : 1
  rw [restrict,← h.columns,placed]

end Canonical

end BMSZ.Counting.CrossAction
