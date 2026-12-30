import CombUnipotent.LeviExtension.CovariantModule
import CombUnipotent.LeviExtension.RegularPost

/-! # Coefficient projections of covariant sections remain covariant -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective

variable {V G U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [AddCommGroup U] [Module ℂ U]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {s : Cover G Q} {H : Subgroup G}
    {W : Type} [AddCommGroup W] [Module ℂ W]

/-- Coefficient projections of covariant sections remain covariant. -/
theorem laurent_section_covariance
    (hl : H ≤ levi s E) (e : W ≃ₗ[ℂ] (ℤ →₀ U)) (D : H → End ℂ U)
    (D' : H → End ℂ W)
    (he : ∀ (h : H) (w : W) (i : ℤ), e (D' h w) i = D h (e w i))
    (f : G → W) (hf : f ∈ covariantModule hE hl D') (i : ℤ) :
    (fun g ↦ e (f g) i) ∈ covariantModule hE hl D := by
  change f ∈ regular (CoverRing.ring s) W ∧
      ∀ (g : G) (h : H), f (g * h.val) = D' h (f g) at hf
  change (fun g ↦ e (f g) i) ∈ regular (CoverRing.ring s) U ∧
      ∀ (g : G) (h : H), e (f (g * h.val)) i = D h (e (f g) i)
  let L₁ : W →ₗ[ℂ] U := (Finsupp.lapply i).comp e.toLinearMap
  have hL (w : W) : L₁ w = e w i := by
    rfl
  have hreg := regular_post hf.1 L₁
  have hreg' : (fun g ↦ e (f g) i) ∈ regular (CoverRing.ring s) U := by
    simpa only [hL] using hreg
  refine ⟨hreg', ?_⟩
  intro g h
  rw [hf.2 g h]
  exact he h (f g) i

end BMSZ.Theory.LeviExtension.CompactBase
