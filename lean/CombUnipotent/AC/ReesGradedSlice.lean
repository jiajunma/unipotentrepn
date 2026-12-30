import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Group.Finset.Pi

/-! # The Laurent image contains every one of its homogeneous components
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {k M X : Type} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup X] [Module k X] (j : M →ₗ[k] (ℤ → X))

theorem homogeneous_slice (E : ℕ → End k M)
    (hE : ∀ n x (i : ℤ), j (E n x) i = if i = n then j x i else 0)
    (hs : ∀ x, ∃ n, ∑ i ∈ Finset.range n, E i x = x) (x : M) (i : ℤ) :
  (fun m : ℤ ↦ if m = i then j x i else 0) ∈ j.range := by
  classical
  by_cases hi : 0 ≤ i
  · refine ⟨E i.toNat x, ?_⟩
    funext m
    rw [hE, Int.toNat_of_nonneg hi]
    by_cases hm : m = i <;> simp [hm]
  · have hi' : i < 0 := by omega
    have hx : j x i = 0 := by
      obtain ⟨n, hn⟩ := hs x
      rw [← hn, map_sum]
      simp only [Finset.sum_apply]
      apply Finset.sum_eq_zero
      intro k hk
      rw [hE]
      have hki : i ≠ (k : ℤ) := by omega
      simp [hki]
    refine ⟨0, ?_⟩
    rw [map_zero]
    funext m
    simp [hx]

end BMSZ.AC.Rees
