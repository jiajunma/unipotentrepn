import CombUnipotent.LeviExtension.CovariantModule
import CombUnipotent.LeviExtension.RegularPost

/-! # Single-coefficient recovery preserves covariance -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective

variable {V G U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [AddCommGroup U] [Module ℂ U]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {s : Cover G Q} {H : Subgroup G}
    {W : Type} [AddCommGroup W] [Module ℂ W]

/-- Single-coefficient recovery preserves covariance. -/
theorem laurent_section_recover (hl : H ≤ levi s E) (e : W ≃ₗ[ℂ] (ℤ →₀ U)) (D : H → End ℂ U) (D' : H → End ℂ W) (he : ∀ (h : H) (w : W) (i : ℤ), e (D' h w) i = D h (e w i)) (i : ℤ) (f : G → U) (hf : f ∈ covariantModule hE hl D) : (fun g ↦ e.symm (Finsupp.single i (f g))) ∈ covariantModule hE hl D' := by
  rcases hf with ⟨hf_reg, hf_cov⟩
  let L₂ : U →ₗ[ℂ] W := e.symm.toLinearMap.comp (Finsupp.lsingle i)
  have hL₂ : ∀ u : U, L₂ u = e.symm (Finsupp.single i u) := by
    intro u
    simp [L₂]
  have hreg : (fun g ↦ e.symm (Finsupp.single i (f g))) ∈
      regular (CoverRing.ring s) W := by
    simpa only [hL₂] using (regular_post hf_reg L₂)
  have haux : ∀ (h : H) (u : U),
      D' h (e.symm (Finsupp.single i u)) =
        e.symm (Finsupp.single i (D h u)) := by
    intro h u
    apply e.injective
    simp only [LinearEquiv.apply_symm_apply]
    apply Finsupp.ext
    intro j
    rw [he h (e.symm (Finsupp.single i u)) j, e.apply_symm_apply]
    by_cases hji : j = i
    · subst j
      simp
    · have hij : i ≠ j := fun h' ↦ hji h'.symm
      simp [Finsupp.single_apply, hji, hij]
  refine ⟨hreg, ?_⟩
  intro g h
  change e.symm (Finsupp.single i (f (g * h.val))) =
    D' h (e.symm (Finsupp.single i (f g)))
  rw [hf_cov g h]
  exact (haux h (f g)).symm

end BMSZ.Theory.LeviExtension.CompactBase
