import CombUnipotent.AC.ReesCuts

/-! # Kernel comparison for the map given by a power
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M] (f : End R M) (I : Submodule R M)

theorem kernel_test (hs : Function.Injective f) (h : ∀ x ∈ I, f x ∈ I)
    (n : ℕ) {x : M} (hx : (f^(n+1)) x ∈ I) :
  x ∈ up f I n ↔ (f^(n+1)) x ∈ down f I (n+1) := by
  have e₁ (u : M) : (f^(n+1)) u = f ((f^n) u) := by rw [pow_succ']; rfl
  have e₂ (u : M) : (f^(n+2)) u = (f^(n+1)) (f u) := by rw [pow_succ f (n+1)]; rfl
  constructor
  · intro hmem
    obtain ⟨_, ⟨y, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.mp hmem
    have hzI : (f^n) z ∈ I := hz
    rw [map_add] at hx ⊢
    have hy : (f^(n+1)) (f y) ∈ I := by
      have h' : (f^(n+1)) z ∈ I := by rw [e₁]; exact h _ hzI
      simpa only [add_sub_cancel_right] using I.sub_mem hx h'
    exact Submodule.mem_sup.mpr ⟨_, ⟨_, hzI, (e₁ z).symm⟩, _,
      ⟨hy, y, e₂ y⟩, add_comm _ _⟩
  · intro hmem
    obtain ⟨_, ⟨w, hw, rfl⟩, v, hv, e⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨y, hy⟩ := hv.2
    have hsub : (f^n) (x - f y) = w := by
      apply hs
      rw [← e₁, map_sub, ← e, ← e₂, hy, add_sub_cancel_right]
    refine Submodule.mem_sup.mpr ⟨f y, ⟨y, rfl⟩, x - f y, ?_, by rw [add_comm, sub_add_cancel]⟩
    change (f^n) (x - f y) ∈ I
    rw [hsub]
    exact hw

end BMSZ.AC.Rees
