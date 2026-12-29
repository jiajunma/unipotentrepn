import CombUnipotent.AC.ReesKernel

/-! # Pulling the composite image back to the middle module
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {R M N P : Type} [Ring R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module R M] [Module R N] [Module R P]
    (f : M →ₗ[R] N) (g : N →ₗ[R] P)

theorem composite_inverse :
  (g.comp f).range.comap g = f.range ⊔ g.ker := by
  apply le_antisymm
  · intro y hy
    change g y ∈ (g.comp f).range at hy
    rcases LinearMap.mem_range.mp hy with ⟨x, hx⟩
    have hx' : g (f x) = g y := by
      simpa only [LinearMap.comp_apply] using hx
    have hker : y - f x ∈ g.ker := by
      rw [LinearMap.mem_ker, map_sub, hx', sub_self]
    have hfx : f x ∈ f.range :=
      LinearMap.mem_range.mpr ⟨x, rfl⟩
    have hfx' : f x ∈ f.range ⊔ g.ker :=
      (show f.range ≤ f.range ⊔ g.ker from le_sup_left) hfx
    have hker' : y - f x ∈ f.range ⊔ g.ker :=
      (show g.ker ≤ f.range ⊔ g.ker from le_sup_right) hker
    have hsum := (f.range ⊔ g.ker).add_mem hfx' hker'
    have hy_eq : f x + (y - f x) = y := by abel
    rwa [hy_eq] at hsum
  · apply sup_le
    · intro y hy
      rcases LinearMap.mem_range.mp hy with ⟨x, hx⟩
      change g y ∈ (g.comp f).range
      apply LinearMap.mem_range.mpr
      refine ⟨x, ?_⟩
      change g (f x) = g y
      rw [hx]
    · intro y hy
      have hy0 : g y = 0 := LinearMap.mem_ker.mp hy
      change g y ∈ (g.comp f).range
      apply LinearMap.mem_range.mpr
      refine ⟨0, ?_⟩
      simp only [LinearMap.comp_apply, map_zero, hy0]

end BMSZ.AC.Orbit
