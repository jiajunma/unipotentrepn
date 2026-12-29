import Mathlib.LinearAlgebra.Isomorphisms

/-! # Vanishing on an intersection quotient
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

theorem vanishes_on_interval {A M : Type} [Ring A] [AddCommGroup M] [Module A M]
    (U V : Submodule A M)
    (a : A)
    (h : ∀ x ∈ V, a • x ∈ U) :
  ∀ x : V ⧸ U.comap V.subtype, a • x = 0 := by
  intro x
  obtain ⟨y, rfl⟩ := (U.comap V.subtype).mkQ_surjective x
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact h y y.prop

end BMSZ.AC.Rees
