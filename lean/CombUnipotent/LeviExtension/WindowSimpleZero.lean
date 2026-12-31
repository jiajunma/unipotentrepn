import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic

/-! # Off-diagonal simple-module maps vanish without mutual isomorphism -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {ι A : Type} [Fintype ι] [Ring A]
    {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module A (V i)]
    [∀ i, IsSimpleModule A (V i)]

/-- Off-diagonal simple-module maps vanish without mutual isomorphism. -/
theorem window_simple_zero (h : ∀ i j, i ≠ j → ¬ Nonempty (V i ≃ₗ[A] V j)) {i j : ι} (hij : i ≠ j) (u : V i →ₗ[A] V j) : u = 0 := by
  by_contra hn
  exact h i j hij ⟨LinearEquiv.ofBijective u (LinearMap.bijective_of_ne_zero (f := u) hn)⟩

end BMSZ.Theory.LeviExtension.CompactBase
