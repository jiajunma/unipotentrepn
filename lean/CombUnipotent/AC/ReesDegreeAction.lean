import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # An action of degree one after specialization
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {k X Y : Type} [Field k] [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] (π : X →ₗ[k] Y) (hs : Function.Surjective π)

include hs in
theorem degrees_raise {I : Type}
    (E : ℕ → End k X)
    (F : ℕ → End k Y)
    (h : ∀ n x, F n (π x) = π (E n x))
    (u : I → X → X)
    (v : I → Y → Y)
    (hu : ∀ i x, π (u i x) = v i (π x))
    (h0 : ∀ i x, E 0 (u i x) = 0)
    (hp : ∀ n i x, E (n+1) (u i x) = u i (E n x)) :
  (∀ i y, F 0 (v i y) = 0) ∧ ∀ n i y, F (n+1) (v i y) = v i (F n y) := by
  constructor
  · intro i y
    obtain ⟨x, rfl⟩ := hs y
    rw [← hu i x, h 0 (u i x), h0 i x, map_zero]
  · intro n i y
    obtain ⟨x, rfl⟩ := hs y
    rw [← hu i x, h (n + 1) (u i x), hp n i x, hu i (E n x), h n x]

end BMSZ.AC.Rees
