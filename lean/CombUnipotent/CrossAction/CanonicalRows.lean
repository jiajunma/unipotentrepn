import CombUnipotent.CrossAction.CanonicalEigen

/-! # Two parameter recursion for the bar comparison without cyclicity -/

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

/-- Both triangularity tests are needed. The source and target may
have different length functions. -/
def Above (m : A ↪ B) (b : Table A) (t : Table B) (i : A) (j : B) :=
  (∀ z, m z = j → b.rank i ≤ b.rank z) ∧ t.rank (m i) ≤ t.rank j

theorem Above.zero {i : A} {j : B} (h : Above m b t i j) :
    diff m b t (seed i) j = 0 := by
  rw [diff_seed,Pi.sub_apply]
  by_cases e : m i = j
  · subst j
    rw [placed,b.diag,t.diag,sub_self]
  rw [t.lower _ _ h.2 e,sub_zero]
  by_cases u : j ∈ Set.range m
  · obtain ⟨z,rfl⟩ := u
    rw [placed,b.lower _ _ (h.1 z rfl) (fun f ↦ e (congrArg m f))]
  exact off _ _ u

/-- A finite record of the downward recursion on the second
parameter. The tests use only ranks and standard generator entries. -/
inductive Cleared (m : A ↪ B) (b : Table A) (t : Table B) (H : I → A → A → Ring)
    (K : I → B → B → Ring) (d : A → ℕ) (i : A) : B → Prop
  | length {j} (test : Above m b t i j) : Cleared m b t H K d i j
  | row {j} (s : I) (c : Ring) (rel : Reached H {a | d a < d i} (H s i - c • seed i))
      (pivot : K s j j ≠ invert c)
      (known : ∀ l, K s l j ≠ 0 → l ≠ j → Cleared m b t H K d i l) :
      Cleared m b t H K d i j

variable {d : A → ℕ} {i : A} {j : B}

theorem Cleared.zero (a : Matched m b t H K)
    (h : ∀ l, d l < d i → diff m b t (seed l) = 0) (p : Cleared m b t H K d i j) :
    diff m b t (seed i) j = 0 := by
  induction p with
  | length test => exact test.zero
  | row s c rel pivot _ ih =>
    exact clear_row (a.eigen h rel) pivot ih

def Recursive (m : A ↪ B) (b : Table A) (t : Table B)
    (H : I → A → A → Ring) (K : I → B → B → Ring) (d : A → ℕ) : Prop :=
  ∀ i, Reached H {a | d a < d i} (seed i) ∨ ∀ j, Cleared m b t H K d i j

theorem Recursive.preserves (p : Recursive m b t H K d) (a : Matched m b t H K) :
    Preserves m b t := by
  apply from_columns
  have f (u : A) : diff m b t (seed u) = 0 := by
    induction u using (measure d).wf.induction with
    | h u ih =>
      rcases p u with h|h
      · exact a.on_span ih h
      exact funext fun v ↦ (h v).zero a ih
  intro u
  exact sub_eq_zero.mp (by rw [← diff_seed]; exact f u)

end Canonical

end BMSZ.Counting.CrossAction
