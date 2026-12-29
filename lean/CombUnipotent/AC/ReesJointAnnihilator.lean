import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Isomorphisms

/-! # The two modules of a common operator quotient
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

theorem simultaneous_annihilator {k A X Y : Type} [Field k] [Ring A] [Algebra k A] [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]
    (a : A) :
  Ideal.Quotient.mkₐ k (Module.annihilator A (X × Y)) a = 0 ↔ (∀ x : X, a • x = 0) ∧ (∀ y : Y, a • y = 0) := by
  change Ideal.Quotient.mk (Module.annihilator A (X × Y)) a = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, Module.mem_annihilator]
  constructor
  · intro h
    constructor
    · intro x
      exact congrArg Prod.fst (h (x, 0))
    · intro y
      exact congrArg Prod.snd (h (0, y))
  · rintro ⟨hx, hy⟩ p
    apply Prod.ext
    · exact hx p.1
    · exact hy p.2

end BMSZ.AC.Rees
