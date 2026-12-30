import CombUnipotent.LeviExtension.EffectiveOrbit

/-! # Stabilizer map equality preserves E in both directions -/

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

/-- Stabilizer map equality preserves E in both directions. -/
theorem witt_levi_preserves (g : V ≃ₗ[ℂ] V) (he : E.map g.toLinearMap = E) :
    (∀ x ∈ E, g x ∈ E) ∧ ∀ x ∈ E, g.symm x ∈ E := by
  constructor
  · exact fun u hu ↦ he ▸ Submodule.mem_map_of_mem hu
  · intro u hu
    rw [← he] at hu
    obtain ⟨z, hz, rfl⟩ := hu
    simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    exact hz

end BMSZ.Theory.LeviExtension.CompactBase
