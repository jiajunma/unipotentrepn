import Mathlib.LinearAlgebra.Isomorphisms

/-! # A lowering operator on both terms of the origin formula
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

theorem lowering_maps {A M : Type} [Ring A] [AddCommGroup M] [Module A M]
    (p q : End A M)
    (a : A)
    (d : M → M)
    (ha : ∀ x, a • x = p (d x))
    (h : ∀ x, d (q x) = q (d x)) :
  (∀ x : M, a • x ∈ p.range ⊔ q.range) ∧ (∀ x : M, x ∈ p.range ⊓ q.range → a • x ∈ (p * q).range) := by
  constructor
  · intro x
    exact (le_sup_left : p.range ≤ p.range ⊔ q.range)
      (LinearMap.mem_range.mpr ⟨d x, (ha x).symm⟩)
  · intro x hx
    obtain ⟨y, hy⟩ := LinearMap.mem_range.mp hx.2
    refine LinearMap.mem_range.mpr ⟨d y, ?_⟩
    change p (q (d y)) = a • x
    rw [← h y, ← ha (q y), hy]

end BMSZ.AC.Rees
