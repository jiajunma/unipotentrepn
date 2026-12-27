import CombUnipotent.CrossAction.CanonicalBranches

/-! # Prove the nonzero Laurent pivots for ordinary ascents -/

noncomputable section

namespace BMSZ.Counting.CrossAction
open Module Finset
open scoped Classical TensorProduct LaurentPolynomial

namespace Canonical

open Table
open LaurentPolynomial (invert)
namespace Simple

theorem w_ne_zero : w ≠ 0 := by
  intro h
  simpa [h] using vw

theorem w_ne_value : w ≠ eigenvalue := by
  intro h
  have he : v = 0 := by simpa [eigenvalue] using h.symm
  simpa [he] using vw

theorem twice_ne_zero : w + w ≠ 0 := by
  intro h
  have c := congrArg (fun z : Ring ↦ z.coeff (-1)) h
  norm_num [w] at c

theorem twice_ne_value : w + w ≠ eigenvalue := by
  intro h
  have c := congrArg (fun z : Ring ↦ z.coeff 1) h
  norm_num [w,v,eigenvalue] at c

theorem value_ne_zero : eigenvalue ≠ 0 := by
  intro h
  have c := congrArg (fun z : Ring ↦ z.coeff 1) h
  norm_num [w,v,eigenvalue] at c

variable {A B I : Type} {i : A} {x y : B}

/-- The local pivot for an ascent against either real eigenvalue. -/
inductive Ascent (x : B) : Simple B → Prop
  | complex (a : B) (ha : a ≠ x) : Ascent x (.up a)
  | one (a b : B) (ha : a ≠ x) (hb : b ≠ x) : Ascent x (.imagI a b)
  | two (a b : B) (ha : a ≠ x) (hb : b ≠ x) : Ascent x (.imagII a b)

theorem Ascent.pivot {r : Simple B} (a : Ascent x r) {c : Ring}
    (h : c = 0 ∨ c = eigenvalue) : column x r x ≠ invert c := by
  rcases h with rfl|rfl <;> cases a <;>
    simp_all [column,seed,w_ne_zero,w_ne_value,twice_ne_zero,twice_ne_value]

theorem compact_pivot (x : B) : column x .compact x ≠ invert (0 : Ring) := by
  simp [column,seed,value_ne_zero]

theorem nonparity_pivot (x : B) : column x .nonparity x ≠ invert eigenvalue := by
  simp [column,Ne.symm value_ne_zero]

end Simple

end Canonical

end BMSZ.Counting.CrossAction
