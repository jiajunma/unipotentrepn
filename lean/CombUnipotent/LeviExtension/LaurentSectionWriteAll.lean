import CombUnipotent.LeviExtension.LaurentSectionReadAll
import CombUnipotent.LeviExtension.LaurentSectionCoefficients
import CombUnipotent.LeviExtension.LaurentSectionWrite
import CombUnipotent.LeviExtension.CovariantModule

/-! # Every section of M is a Laurent write -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective

variable {V G U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [AddCommGroup U] [Module ℂ U]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {s : Cover G Q} {H : Subgroup G}
    {W : Type} [AddCommGroup W] [Module ℂ W]

/-- Every section of M is a Laurent write. -/
theorem laurent_section_write_all
    (hl : H ≤ levi s E) (e : W ≃ₗ[ℂ] (ℤ →₀ U)) (D : H → End ℂ U) (D' : H → End ℂ W)
    (he : ∀ (h : H) (w : W) (i : ℤ), e (D' h w) i = D h (e w i)) :
    ∀ (f : G → W) (hf : f ∈ covariantModule hE hl D'),
      ∃ x : ℤ →₀ ↥(covariantModule hE hl D),
        laurentSectionWrite e (covariantModule hE hl D) x = f := by
  intro f hf
  obtain ⟨x, hx⟩ :=
    laurent_section_read_all (hE := hE) (hl := hl) (e := e) (D := D)
      (D' := D') (he := he) (f := f) (hf := hf)
  refine ⟨x, ?_⟩
  funext g
  apply e.injective
  apply Finsupp.ext
  intro i
  rw [laurent_section_coefficients]
  exact hx i g

end BMSZ.Theory.LeviExtension.CompactBase
