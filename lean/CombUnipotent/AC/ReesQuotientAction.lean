import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.Module.End
import Mathlib.Algebra.Module.Hom

/-! # Descend the operator action through a surjection of rings
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {A R M : Type} [Ring A] [Ring R] [AddCommGroup M] [Module A M]
    (σ : A →+* R) (h : ∀ a : A, σ a = 0 → ∀ m : M, a • m = 0)

include h in
theorem quotient_action (hs : Function.Surjective σ) :
  ∃ p : R →+* AddMonoid.End M, ∀ (a : A) (x : M), p (σ a) x = a • x := by
  have hker : RingHom.ker σ ≤ RingHom.ker (Module.toAddMonoidEnd A M) := by
    intro a ha
    rw [RingHom.mem_ker] at ha ⊢
    ext m
    exact h a ha m
  refine ⟨σ.liftOfSurjective hs ⟨Module.toAddMonoidEnd A M, hker⟩, ?_⟩
  intro a x
  rw [RingHom.liftOfSurjective_comp_apply]
  rfl

end BMSZ.AC.Rees
