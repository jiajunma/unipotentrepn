import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Group.Finset.Pi

/-! # Finite support from the given homogeneous projections
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {k M X : Type} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup X] [Module k X] (j : M →ₗ[k] (ℤ → X))

theorem homogeneous_support (E : ℕ → End k M)
    (hE : ∀ n x (i : ℤ), j (E n x) i = if i = n then j x i else 0)
    (hs : ∀ x, ∃ n, ∑ i ∈ Finset.range n, E i x = x) (x : M) :
  (Function.support (j x)).Finite := by
  obtain ⟨n, hn⟩ := hs x
  refine (Finset.finite_toSet ((Finset.range n).image (fun a : ℕ => (a : ℤ)))).subset ?_
  intro i hi
  by_contra h
  apply hi
  calc
    j x i = j (∑ a ∈ Finset.range n, E a x) i := by rw [hn]
    _ = ∑ a ∈ Finset.range n, j (E a x) i := by rw [map_sum, Finset.sum_apply]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      rw [hE, if_neg]
      intro he
      exact h (Finset.mem_image.mpr ⟨a, ha, he.symm⟩)

end BMSZ.AC.Rees
