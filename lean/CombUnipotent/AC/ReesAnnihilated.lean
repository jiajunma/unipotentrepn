import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Annihilation by the origin ideal is preserved by isomorphisms and subquotients
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {A R M : Type} [Ring A] [Ring R] [AddCommGroup M] [Module A M]
    (σ : A →+* R) (h : ∀ a : A, σ a = 0 → ∀ m : M, a • m = 0)

include h in
theorem annihilates_subquotients (U : Submodule A M) :
  (∀ a : A, σ a = 0 → ∀ m : U, a • m = 0) ∧
    (∀ a : A, σ a = 0 → ∀ m : M ⧸ U, a • m = 0) := by
  constructor
  · intro a ha m
    exact Subtype.ext (h a ha m.val)
  · intro a ha m
    obtain ⟨x, rfl⟩ := U.mkQ_surjective m
    rw [← map_smul, h a ha x, map_zero]

include h in
theorem annihilates_transfer {N : Type} [AddCommGroup N] [Module A N] (e : M ≃ₗ[A] N) :
  ∀ a : A, σ a = 0 → ∀ x : N, a • x = 0 := by
  intro a ha x
  obtain ⟨y, rfl⟩ := e.surjective x
  rw [← map_smul e a y, h a ha y, map_zero]

end BMSZ.AC.Rees
