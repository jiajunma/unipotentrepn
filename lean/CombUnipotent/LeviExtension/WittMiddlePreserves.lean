import CombUnipotent.LeviExtension.EffectiveOrbit
import CombUnipotent.LeviExtension.WittLeviPreserves

/-! # Compact stabilizer elements map the middle summand onto itself -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective

open Analysis.SectionTen.Moment
open scoped TensorProduct
variable {V G : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {s : Cover G Q} {H : Subgroup G}

/-- Compact stabilizer elements map the middle summand onto itself. -/
theorem witt_middle_preserves (g : V ≃ₗ[ℂ] V) (hg : g ∈ Q.complexK) (he : E.map g.toLinearMap = E) : (middle Q E).map g.toLinearMap = middle Q E := by
  have hl : ∀ x ∈ E, g x ∈ E := fun u hu ↦ he ▸ Submodule.mem_map_of_mem hu
  have hi : ∀ x ∈ E, g.symm x ∈ E := by
    intro u hu
    rw [← he] at hu
    obtain ⟨z, hz, rfl⟩ := hu
    simpa only [LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  have hg' : g.symm ∈ Q.complexK := Q.complexK.inv_mem hg
  have hM : ∀ x ∈ middle Q E, g x ∈ middle Q E := middle_stable hg hi
  have hMi : ∀ x ∈ middle Q E, g.symm x ∈ middle Q E :=
    middle_stable (Q := Q) (E := E) (g := g.symm) hg' (by
      intro u hu
      simpa using hl u hu)
  apply le_antisymm
  · intro y hy
    rcases Submodule.mem_map.mp hy with ⟨x, hx, hxy⟩
    rw [← hxy]
    exact hM x hx
  · intro y hy
    exact Submodule.mem_map.mpr ⟨g.symm y, hMi y hy, g.apply_symm_apply y⟩

end BMSZ.Theory.LeviExtension.CompactBase
