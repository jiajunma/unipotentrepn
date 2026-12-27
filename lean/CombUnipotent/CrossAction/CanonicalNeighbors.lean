import CombUnipotent.CrossAction.CanonicalPivot

/-! # Reciprocal cross and Cayley neighbors determine the full row support -/

noncomputable section

namespace BMSZ.Counting.CrossAction
open Module Finset
open scoped Classical TensorProduct LaurentPolynomial

namespace Canonical

open Table
namespace Simple

variable {A B I : Type}

def matrix (r : I → A → Simple A) (s : I) (i : A) : A → Ring := column i (r s i)

def Near (x : A) : Simple A → Prop
  | up a | down a => x = a
  | imagI a b | realI a b | imagII a b | realII a b => x = a ∨ x = b
  | compact | nonparity => False

theorem support {i j : A} (r : Simple A) (h : column i r j ≠ 0) (e : j ≠ i) :
    Near j r := by
  by_contra f
  cases r <;> simp only [Near,not_or] at f <;>
    simp_all [column,seed,Ne.symm e] <;>
    simp [Ne.symm f.1,Ne.symm f.2] at h

/-- The Cayley pairs in a rank-one orbit are read from either end.
Within a pair of the same length the cross action interchanges them. -/
def Reciprocal (r : A → Simple A) (i : A) : Prop :=
  match r i with
  | up a => r a = down i
  | down a => r a = up i
  | imagI a b => r a = imagI i b ∧ (r b = realI i a ∨ r b = realI a i)
  | realI a b => r a = imagI b i ∧ r b = imagI a i
  | imagII a b => r a = realII b i ∧ r b = realII a i
  | realII a b => r a = realII i b ∧ (r b = imagII i a ∨ r b = imagII a i)
  | compact | nonparity => True

theorem Reciprocal.flip {r : A → Simple A} {i j : A}
    (h : Reciprocal r i) (e : Near j (r i)) : Near i (r j) := by
  unfold Reciprocal at h
  cases t : r i <;> rw [t] at h e <;> simp only [Near] at h e
  · subst j; rw [h]; rfl
  · subst j; rw [h]; rfl
  · rcases e with rfl|rfl
    · rw [h.1]; exact Or.inl rfl
    rcases h.2 with a|a <;> rw [a]
    · exact Or.inl rfl
    exact Or.inr rfl
  · rcases e with rfl|rfl
    · rw [h.1]; exact Or.inr rfl
    rw [h.2]; exact Or.inr rfl
  · rcases e with rfl|rfl
    · rw [h.1]; exact Or.inr rfl
    rw [h.2]; exact Or.inr rfl
  · rcases e with rfl|rfl
    · rw [h.1]; exact Or.inl rfl
    rcases h.2 with a|a <;> rw [a]
    · exact Or.inl rfl
    exact Or.inr rfl

theorem row {r : I → A → Simple A} {s : I}
    (h : ∀ x, Reciprocal (r s) x) {i j : A}
    (v : matrix r s j i ≠ 0) (u : j ≠ i) : Near j (r s i) :=
  (h j).flip (support _ v u.symm)

end Simple

end Canonical

end BMSZ.Counting.CrossAction
