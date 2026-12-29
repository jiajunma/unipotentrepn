import CombUnipotent.AC.ReesKernel

/-! # The two nested kernels in a composite
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {R M N P : Type} [Ring R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module R M] [Module R N] [Module R P]
    (f : M →ₗ[R] N) (g : N →ₗ[R] P)

theorem upper_kernel :
  (g.comp f).ker = g.ker.comap f ∧ f.ker ≤ (g.comp f).ker := by
  constructor
  · exact Submodule.ext fun x => Iff.rfl
  · intro x hx
    change f x = 0 at hx
    change g (f x) = 0
    rw [hx, map_zero]

end BMSZ.AC.Orbit
