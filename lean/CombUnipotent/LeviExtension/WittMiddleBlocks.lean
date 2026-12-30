import CombUnipotent.LeviExtension.WittLeviPreserves

/-! # All three summands and their inverses are stable -/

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

/-- All three summands and their inverses are stable. -/
theorem witt_middle_blocks
    (g : V ≃ₗ[ℂ] V) (hg : g ∈ Q.complexK)
    (he : E.map g.toLinearMap = E) :
    (∀ x ∈ E, g x ∈ E) ∧
    (∀ x ∈ E, g.symm x ∈ E) ∧
    (∀ x ∈ opposite Q E, g x ∈ opposite Q E) ∧
    (∀ x ∈ opposite Q E, g.symm x ∈ opposite Q E) ∧
    (∀ x ∈ middle Q E, g x ∈ middle Q E) ∧
    (∀ x ∈ middle Q E, g.symm x ∈ middle Q E) := by
  have hl : ∀ x ∈ E, g x ∈ E := fun u hu ↦ he ▸ Submodule.mem_map_of_mem hu
  have hi : ∀ x ∈ E, g.symm x ∈ E := by
    intro u hu
    rw [← he] at hu
    obtain ⟨z, hz, rfl⟩ := hu
    simpa only [LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  have hgi : g.symm ∈ Q.complexK := Q.complexK.inv_mem hg
  refine ⟨hl, hi, opposite_stable hg hl, opposite_stable hgi hi,
    middle_stable hg hi, ?_⟩
  apply middle_stable hgi
  simpa using hl

end BMSZ.Theory.LeviExtension.CompactBase
