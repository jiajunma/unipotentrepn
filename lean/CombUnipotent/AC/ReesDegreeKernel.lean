import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Degree projections preserve the sum of parameter images
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {k X Y : Type} [Field k] [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] (π : X →ₗ[k] Y) (hs : Function.Surjective π)

theorem degree_kernel
    (E : ℕ → End k X) (p q : X → X)
    (hp : ∀ x, π (p x) = 0)
    (hq : ∀ x, π (q x) = 0)
    (hk : ∀ x, π x = 0 → ∃ y z, x = p y + q z)
    (ha : ∀ x, E 0 (p x) = 0)
    (hb : ∀ x, E 0 (q x) = 0)
    (hc : ∀ n x, E (n+1) (p x) = p (E n x))
    (hd : ∀ n x, E (n+1) (q x) = q (E n x)) :
  ∀ n x, π x = 0 → π (E n x) = 0 := by
  intro n x hx
  obtain ⟨y, z, rfl⟩ := hk x hx
  cases n with
  | zero =>
      rw [map_add, ha, hb, add_zero, map_zero]
  | succ n =>
      rw [map_add, hc, hd, map_add, hp, hq, add_zero]

end BMSZ.AC.Rees
