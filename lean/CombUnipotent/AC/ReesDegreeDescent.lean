import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Descent of degree projections along a linear quotient
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {k X Y : Type} [Field k] [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] (π : X →ₗ[k] Y) (hs : Function.Surjective π)

include hs in
theorem degree_descends
    (E : ℕ → End k X)
    (he : ∀ n x, π x = 0 → π (E n x) = 0) :
  ∃ F : ℕ → End k Y, ∀ n x, F n (π x) = π (E n x) := by
  obtain ⟨j, hj⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  refine ⟨fun n => π.comp ((E n).comp j), ?_⟩
  intro n x
  have h : π (j (π x) - x) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact congrArg (fun f : Y →ₗ[k] Y => f (π x)) hj
  have h' := he n (j (π x) - x) h
  rw [map_sub, map_sub, sub_eq_zero] at h'
  exact h'

end BMSZ.AC.Rees
