import CombUnipotent.LeviExtension.LaurentSectionRecover
import CombUnipotent.LeviExtension.LaurentSectionApply

/-! # Finite Laurent combinations of covariant sections remain covariant -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective

variable {V G U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [AddCommGroup U] [Module ℂ U]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {s : Cover G Q} {H : Subgroup G}
    {W : Type} [AddCommGroup W] [Module ℂ W]

/-- Finite Laurent combinations of covariant sections remain covariant. -/
theorem laurent_section_assemble (hl : H ≤ levi s E)
    (e : W ≃ₗ[ℂ] (ℤ →₀ U)) (D : H → End ℂ U) (D' : H → End ℂ W)
    (he : ∀ (h : H) (w : W) (i : ℤ), e (D' h w) i = D h (e w i)) :
    ∀ (x : ℤ →₀ ↥(covariantModule hE hl D)),
      laurentSectionWrite e (covariantModule hE hl D) x ∈
        covariantModule hE hl D' := by
  intro x
  refine Finsupp.induction x ?_ ?_
  · rw [map_zero]
    exact (covariantModule hE hl D').zero_mem
  · intro i u y hi hy ih
    rw [map_add]
    apply add_mem
    · have hsingle : laurentSectionWrite e (covariantModule hE hl D) (Finsupp.single i u) =
          fun g ↦ e.symm (Finsupp.single i (u.val g)) := by
        funext g
        exact laurent_section_apply e (covariantModule hE hl D) i u g
      rw [hsingle]
      exact laurent_section_recover hE hl e D D' he i u.val u.property
    · exact ih

end BMSZ.Theory.LeviExtension.CompactBase
