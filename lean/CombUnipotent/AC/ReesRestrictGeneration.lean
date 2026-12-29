import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.RingTheory.Finiteness.Basic

/-! # Generation inside the operator subalgebra
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {k A : Type} [Field k] [Ring A] [Algebra k A] (S : Subalgebra k A)

theorem restricted_generation (T : Set S) (h : Algebra.adjoin k (S.val '' T) = S) :
  Algebra.adjoin k T = ⊤ := by
  rw [Algebra.adjoin_image] at h
  refine le_antisymm le_top ?_
  intro x hx
  have hx' : (x : A) ∈ (Algebra.adjoin k T).map S.val := by
    rw [h]
    exact x.property
  rcases hx' with ⟨y, hy, hxy⟩
  have hyx : y = x := Subtype.ext hxy
  rw [← hyx]
  exact hy

end BMSZ.AC.Rees
