import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # A finite sum of degree components separates on the quotient
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {k X Y : Type} [Field k] [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] (π : X →ₗ[k] Y) (hs : Function.Surjective π)

include hs in
theorem degree_separates
    (E : ℕ → End k X)
    (F : ℕ → End k Y)
    (h : ∀ n x, F n (π x) = π (E n x))
    (hd : ∀ x, ∃ n, ∑ i ∈ Finset.range n, E i x = x) :
  ∀ y, (∀ n, F n y = 0) → y = 0 := by
  intro y hy
  obtain ⟨x, rfl⟩ := hs y
  obtain ⟨n, hn⟩ := hd x
  calc
    π x = π (∑ i ∈ Finset.range n, E i x) := congrArg π hn.symm
    _ = ∑ i ∈ Finset.range n, π (E i x) := map_sum π _ _
    _ = 0 := Finset.sum_eq_zero fun i _ => (h i x).symm.trans (hy i)

end BMSZ.AC.Rees
