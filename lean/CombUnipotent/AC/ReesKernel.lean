import CombUnipotent.AC.ReesAxis

/-! # Two quotient maps with the same kernel
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {R : Type} [Ring R]

theorem quotient_iso {D U V : Type} [AddCommGroup D] [Module R D]
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    (f : D →ₗ[R] U) (g : D →ₗ[R] V)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : ∀ x, f x = 0 ↔ g x = 0) :
  Nonempty (U ≃ₗ[R] V) := by
  have k : LinearMap.ker f = LinearMap.ker g := by
    ext x
    exact h x
  exact ⟨(f.quotKerEquivOfSurjective hf).symm.trans
    ((Submodule.quotEquivOfEq _ _ k).trans
      (g.quotKerEquivOfSurjective hg))⟩

end BMSZ.AC.Rees
