import CombUnipotent.LeviExtension.LaurentSectionIdentify
import CombUnipotent.LeviExtension.LaurentSectionApply

/-! # The same equivalence satisfies the single-term formula -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective

variable {V G U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [AddCommGroup U] [Module ℂ U]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {s : Cover G Q} {H : Subgroup G}
    {W : Type} [AddCommGroup W] [Module ℂ W]

/-- The same equivalence satisfies the single-term formula. -/
theorem laurent_section_identify_single
    (hl : H ≤ levi s E) (e : W ≃ₗ[ℂ] (ℤ →₀ U)) (D : H → End ℂ U) (D' : H → End ℂ W)
    (he : ∀ (h : H) (w : W) (i : ℤ), e (D' h w) i = D h (e w i)) :
    ∃ J : ↥(covariantModule hE hl D') ≃ₗ[ℂ] (ℤ →₀ ↥(covariantModule hE hl D)),
      (∀ x : ℤ →₀ ↥(covariantModule hE hl D),
          (J.symm x).val = laurentSectionWrite e (covariantModule hE hl D) x) ∧
        (∀ (i : ℤ) (f : ↥(covariantModule hE hl D)) (g : G),
          (J.symm (Finsupp.single i f)).val g =
            e.symm (Finsupp.single i (f.val g))) := by
  obtain ⟨J, hJ⟩ := laurent_section_identify (hE := hE) (hl := hl) (e := e) (D := D) (D' := D') (he := he)
  refine ⟨J, hJ, ?_⟩
  intro i f g
  rw [hJ (Finsupp.single i f)]
  exact laurent_section_apply e (covariantModule hE hl D) i f g

end BMSZ.Theory.LeviExtension.CompactBase
