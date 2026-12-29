import Mathlib.LinearAlgebra.Isomorphisms

/-! # Reversing the lowering direction
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

theorem lowering_swap {A M : Type} [Ring A] [AddCommGroup M] [Module A M]
    (p q : End A M)
    (a : A)
    (h : Commute p q)
    (ha : (∀ x : M, a • x ∈ p.range ⊔ q.range) ∧ (∀ x : M, x ∈ p.range ⊓ q.range → a • x ∈ (p * q).range)) :
  (∀ x : M, a • x ∈ q.range ⊔ p.range) ∧ (∀ x : M, x ∈ q.range ⊓ p.range → a • x ∈ (q * p).range) := by
  rw [sup_comm, inf_comm, ← h.eq]
  exact ha

end BMSZ.AC.Rees
