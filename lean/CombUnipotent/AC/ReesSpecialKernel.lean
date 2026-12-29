import CombUnipotent.AC.ReesKernel

/-! # Stability of the kernel along the axis
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {A M N : Type} [Ring A] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (f : End A M) (g : End A N) (i : M →ₗ[A] N) (h : ∀ x, i (f x) = g (i x))

include h in
theorem special_kernel :
  ∀ x ∈ i.ker, f x ∈ i.ker := by
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  rw [h, hx, g.map_zero]

end BMSZ.AC.Rees
