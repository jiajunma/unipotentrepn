import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Group.Finset.Pi

/-! # The generated operator algebra preserves every cutoff
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {k M X : Type} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup X] [Module k X] (j : M →ₗ[k] (ℤ → X))

theorem preserves_cutoff {A : Type} [Ring A] [Algebra k A] [Module A M] [IsScalarTower k A M] (S : Set A) (b : ℤ)
    (hs : ∀ a ∈ S, ∀ x : M, (∀ i ≤ b, j x i = 0) → ∀ i ≤ b, j (a • x) i = 0)
    (a : A) (ha : a ∈ Algebra.adjoin k S) :
  ∀ x : M, (∀ i ≤ b, j x i = 0) → ∀ i ≤ b, j (a • x) i = 0 := by
  refine Algebra.adjoin_induction
    (motive := fun v _ ↦ ∀ x : M, (∀ i ≤ b, j x i = 0) → ∀ i ≤ b, j (v • x) i = 0)
    ?_ ?_ ?_ ?_ ha
  · intro y hy
    exact hs y hy
  · intro r z hz i hi
    rw [IsScalarTower.algebraMap_smul A r z, map_smul]
    change r • (j z i) = 0
    rw [hz i hi, smul_zero]
  · intro u v hu hv ihu ihv z hz i hi
    rw [add_smul, map_add]
    change j (u • z) i + j (v • z) i = 0
    rw [ihu z hz i hi, ihv z hz i hi, add_zero]
  · intro u v hu hv ihu ihv z hz i hi
    rw [mul_smul]
    exact ihu (v • z) (fun l hl => ihv z hz l hl) i hi

end BMSZ.AC.Rees
