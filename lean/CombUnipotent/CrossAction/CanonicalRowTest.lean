import CombUnipotent.CrossAction.CanonicalNeighbors

/-! # Check the second recursion directly on the root types and their Cayley neighbors -/

noncomputable section

namespace BMSZ.Counting.CrossAction
open Module Finset
open scoped Classical TensorProduct LaurentPolynomial

namespace Canonical

open Table
open LaurentPolynomial (invert)
namespace Simple

/-- Cases where a generator gives a scalar modulo previously computed
columns. For real II it suffices that the inverse transform is lower. -/
inductive ScalarAt {A : Type} (r : A → Simple A) (U : Set A) (i : A) : Ring → Prop
  | compact (h : r i = .compact) : ScalarAt r U i eigenvalue
  | nonparity (h : r i = .nonparity) : ScalarAt r U i 0
  | two (a x : A) (h : r i = .realII a x) (low : x ∈ U) : ScalarAt r U i eigenvalue

inductive Pivot {B : Type} (j : B) (r : Simple B) : Ring → Prop
  | ascent {c : Ring} (hc : c = 0 ∨ c = eigenvalue) (a : Ascent j r) : Pivot j r c
  | compact (h : r = .compact) : Pivot j r 0
  | nonparity (h : r = .nonparity) : Pivot j r eigenvalue

variable {A B I : Type} {R : I → A → Simple A} {S : I → B → Simple B}
    {U : Set A} {s : I} {i : A} {j : B} {c : Ring}

theorem Pivot.ne {r : Simple B} (p : Pivot j r c) : column j r j ≠ invert c := by
  cases p with
  | ascent h a => exact a.pivot h
  | compact h => rw [h]; exact compact_pivot j
  | nonparity h => rw [h]; exact nonparity_pivot j

variable [Fintype A]

theorem ScalarAt.relation (p : ScalarAt (R s) U i c) (h : Reciprocal (R s) i) :
    Reached (matrix R) U (matrix R s i - c • seed i) := by
  cases p with
  | compact e => exact compact_descent (by rw [matrix,e])
  | nonparity e => exact nonparity_ascent (by rw [matrix,e])
  | two a x e hx =>
    apply realII_descent (x := x) (y := a) _ (by rw [matrix,e]) hx
    unfold Reciprocal at h
    rw [e] at h
    rcases h.2 with t|t
    · rw [matrix,t]
    rw [matrix,t,column,column,add_comm (seed a)]

variable {m : A ↪ B} {b : Table A} {t : Table B} {d : A → ℕ}

theorem step (src : Reciprocal (R s) i)
    (tgt : ∀ y, Reciprocal (S s) y)
    (p : ScalarAt (R s) {z | d z < d i} i c) (q : Pivot j (S s j) c)
    (h : ∀ y, Near y (S s j) → Cleared m b t (matrix R) (matrix S) d i y) :
    Cleared m b t (matrix R) (matrix S) d i j :=
  .row s c (p.relation src) q.ne fun y hy e ↦ h y (row tgt hy e)

end Simple

end Canonical

end BMSZ.Counting.CrossAction
