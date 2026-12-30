import CombUnipotent.LeviExtension.LaurentSectionSupport
import CombUnipotent.LeviExtension.LaurentSectionCovariance

/-! # Every covariant section is read off from a finitely supported family in F -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective

variable {V G U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [AddCommGroup U] [Module ℂ U]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {s : Cover G Q} {H : Subgroup G}
    {W : Type} [AddCommGroup W] [Module ℂ W]

/-- Every covariant section is read off from a finitely supported family in F. -/
theorem laurent_section_read_all (hl : H ≤ levi s E) (e : W ≃ₗ[ℂ] (ℤ →₀ U)) (D : H → End ℂ U) (D' : H → End ℂ W) (he : ∀ (h : H) (w : W) (i : ℤ), e (D' h w) i = D h (e w i)) :
    ∀ (f : G → W) (hf : f ∈ covariantModule hE hl D'), ∃ x : ℤ →₀ ↥(covariantModule hE hl D), ∀ (i : ℤ) (g : G), (x i).val g = e (f g) i := by
  classical
  intro f hf
  have hfreg : f ∈ regular (CoverRing.ring s) W := hf.1
  obtain ⟨t, hsupp⟩ := laurent_section_support (A := CoverRing.ring s) e f hfreg
  have hc : ∀ i : ℤ, (fun g ↦ e (f g) i) ∈ covariantModule hE hl D := by
    intro i
    exact laurent_section_covariance hE hl e D D' he f hf i
  let a : ∀ i : ℤ, ↥(covariantModule hE hl D) := fun i ↦ ⟨fun g ↦ e (f g) i, hc i⟩
  have hfin : ∀ i : ℤ, a i ≠ 0 → i ∈ t := by
    intro i hne
    by_contra hi
    apply hne
    apply Subtype.ext
    funext g
    change e (f g) i = 0
    exact hsupp g i hi
  refine ⟨Finsupp.onFinset t a hfin, ?_⟩
  intro i g
  rfl

end BMSZ.Theory.LeviExtension.CompactBase
