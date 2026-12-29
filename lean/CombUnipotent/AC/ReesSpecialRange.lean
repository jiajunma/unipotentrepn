import CombUnipotent.AC.ReesKernel

/-! # Stability of an intertwined image
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {A M N : Type} [Ring A] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (f : End A M) (g : End A N) (i : M →ₗ[A] N) (h : ∀ x, i (f x) = g (i x))

include h in
theorem special_range :
  ∀ y ∈ i.range, g y ∈ i.range := by
  intro y hy
  obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
  exact LinearMap.mem_range.mpr ⟨f x, h x⟩

end BMSZ.AC.Rees
