import CombUnipotent.LeviExtension.RegularTranslateIntertwining
import CombUnipotent.LeviExtension.CovariantTranslateIso
import CombUnipotent.LeviExtension.CovariantSurjective

/-! # Every vector after scalar extension is the value of a section at the geometric point -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open scoped TensorProduct
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective

variable {V G U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [AddCommGroup U] [Module ℂ U]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {s : Cover G Q} {H : Subgroup G}
    {Ω : Type} [Field Ω] [Algebra ℂ Ω]

/-- Every vector after scalar extension is the value of a section at the geometric point. -/
theorem regular_map_surjective (hs : ClassicalCover s) (hl : H ≤ levi s E)
    (hc : levi s E ⊓ s.realCompact ≤ H)
    (ρ : H →* End ℂ U) (hρ : ∀ u, (fun h ↦ ρ h u) ∈ regular (leviRing s H) U)
    (χ : CoverRing.ring s →ₐ[ℂ] Ω) :
    Function.Surjective (geometricPointEvaluation hE hl (fun h ↦ ρ h⁻¹) χ) := by
  rw [← regular_translate_intertwining hE hs hl (fun h ↦ ρ h⁻¹) χ]
  obtain ⟨w, hw, hthird⟩ :=
    covariant_translate_iso hE hs hl (fun h ↦ ρ h⁻¹) χ
  rw [← hw]
  intro y
  obtain ⟨x, hx⟩ :=
    (LinearMap.baseChange_surjective Ω
      (covariant_surjective hE hs hl hc ρ hρ)) y
  obtain ⟨z, hz⟩ := w.surjective x
  refine ⟨z, ?_⟩
  have hz' : w.toLinearMap z = x := hz
  rw [LinearMap.comp_apply, hz']
  exact hx

end BMSZ.Theory.LeviExtension.CompactBase
