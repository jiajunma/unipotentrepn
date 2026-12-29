import CombUnipotent.AC.ReesPiece
import CombUnipotent.AC.ReesProduct
import CombUnipotent.AC.ReesStable

/-! # Subtracting the intersection term at a finite stage
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M] (s t : End R M)

variable {G : Type*} [AddCommGroup G] {c : Submodule R M → Submodule R M → G}

/-- At each step the two remaining intervals lose isomorphic layers. -/
theorem difference (h : Commute s t) (hs : Function.Injective s)
    (a : additiveOn s t c) (n : ℕ) :
    c (up s t.range n) ⊤ - c (s * t).range (down s t.range n) =
      c (s.range ⊔ t.range) ⊤ - c (s * t).range (s.range ⊓ t.range) := by
  have hv := range_stable s t h
  induction n with
  | zero => rw [up_zero, down_zero _ _ hv]
  | succ n ih =>
    have h₁ := up_mono s t.range hv (Nat.le_succ n)
    have h₂ := down_anti s t.range (Nat.le_succ n)
    have hu : s.range ⊔ t.range ≤ up s t.range n := by
      rw [← up_zero s t.range]
      exact up_mono s t.range hv (Nat.zero_le n)
    have hd : down s t.range n ≤ s.range ⊓ t.range := by
      rw [← down_zero s t.range hv]
      exact down_anti s t.range (Nat.zero_le n)
    have hl : (s * t).range ≤ down s t.range (n+1) := by
      rw [← range_product]
      exact le_sup_left
    have e := a.2 _ _ _ _ ⟨h₁, Or.inl hu⟩ ⟨h₂, Or.inr ⟨hl, hd⟩⟩ (piece s t.range hs hv n)
    rw [← ih, a.1 _ _ _ ⟨le_top, Or.inl hu⟩ h₁ le_top,
      a.1 _ _ _ ⟨hl.trans h₂, Or.inr ⟨le_rfl, hd⟩⟩ hl h₂, e]
    abel

end BMSZ.AC.Rees
