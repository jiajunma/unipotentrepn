import CombUnipotent.AC.ReesKernel

/-! # An injective target parameter makes the kernel saturated
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {A M N : Type} [Ring A] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (f : End A M) (g : End A N) (i : M →ₗ[A] N) (h : ∀ x, i (f x) = g (i x))

include h in
theorem special_preimage (hg : Function.Injective g) :
  ∀ x, f x ∈ i.ker → x ∈ i.ker := by
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  apply hg
  rw [← h x, hx, map_zero]

end BMSZ.AC.Rees
