import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.RingTheory.Finiteness.Basic

/-! # Images of Lie letters and central parameters in the ambient action
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {k A : Type} [Field k] [Ring A] [Algebra k A] (S : Subalgebra k A)

theorem restricted_image {L : Type} (a b : S) (D : L → S) :
  S.val '' (({a,b} : Set S) ∪ Set.range D) = (({S.val a,S.val b} : Set A) ∪ Set.range fun x ↦ S.val (D x)) := by
  simp only [Set.image_union, Set.image_insert_eq, Set.image_singleton, ← Set.range_comp, Function.comp_def]

end BMSZ.AC.Rees
