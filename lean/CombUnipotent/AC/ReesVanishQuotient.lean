import Mathlib.LinearAlgebra.Isomorphisms

/-! # Vanishing on an unsaturated quotient
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

theorem vanishes_on_origin {A M : Type} [Ring A] [AddCommGroup M] [Module A M]
    (U : Submodule A M)
    (a : A)
    (h : ∀ x : M, a • x ∈ U) :
  ∀ x : M ⧸ U, a • x = 0 := by
  intro x
  obtain ⟨y, rfl⟩ := U.mkQ_surjective x
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact h y

end BMSZ.AC.Rees
