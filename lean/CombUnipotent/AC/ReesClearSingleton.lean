import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Group.Finset.Pi

/-! # Clearing Laurent powers exhausts the coefficient space
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {k M X : Type} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup X] [Module k X] (j : M →ₗ[k] (ℤ → X))

theorem clear_singleton
    (hl : ∀ z : ℤ → X, (Function.support z).Finite → ∃ (n : ℕ) (x : M), ∀ i : ℤ, j x i = z (i-n)) (y : X) :
  ∃ i : ℤ, (fun m : ℤ ↦ if m = i then y else 0) ∈ j.range := by
  let z : ℤ → X := fun m => if m = 0 then y else 0
  have hz : (Function.support z).Finite := by
    refine (Set.finite_singleton (0 : ℤ)).subset ?_
    intro a ha
    change z a ≠ 0 at ha
    rw [Set.mem_singleton_iff]
    by_contra h
    exact ha (by simp [z, h])
  obtain ⟨n, x, hx⟩ := hl z hz
  refine ⟨(n : ℤ), ⟨x, ?_⟩⟩
  funext m
  rw [hx m]
  by_cases h : m = (n : ℤ)
  · subst m
    simp [z]
  · have hm : m - (n : ℤ) ≠ 0 := by
      intro hm
      exact h (sub_eq_zero.mp hm)
    simp [z, h, hm]

end BMSZ.AC.Rees
