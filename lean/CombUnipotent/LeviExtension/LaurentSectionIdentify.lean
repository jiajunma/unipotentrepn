import CombUnipotent.LeviExtension.LaurentSectionWriteAll
import CombUnipotent.LeviExtension.LaurentSectionAssemble
import CombUnipotent.LeviExtension.LaurentSectionOneToOne
import CombUnipotent.LeviExtension.LaurentSectionWrite
import CombUnipotent.LeviExtension.CovariantModule

/-! # The Laurent write gives the required inverse linear equivalence -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective

variable {V G U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [AddCommGroup U] [Module ℂ U]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {s : Cover G Q} {H : Subgroup G}
    {W : Type} [AddCommGroup W] [Module ℂ W]

/-- The Laurent write gives the required inverse linear equivalence. -/
theorem laurent_section_identify
    (hl : H ≤ levi s E) (e : W ≃ₗ[ℂ] (ℤ →₀ U)) (D : H → End ℂ U) (D' : H → End ℂ W)
    (he : ∀ (h : H) (w : W) (i : ℤ), e (D' h w) i = D h (e w i)) :
    ∃ J : ↥(covariantModule hE hl D') ≃ₗ[ℂ] (ℤ →₀ ↥(covariantModule hE hl D)),
      ∀ x : ℤ →₀ ↥(covariantModule hE hl D),
        (J.symm x).val = laurentSectionWrite e (covariantModule hE hl D) x := by
  let L : (ℤ →₀ ↥(covariantModule hE hl D)) →ₗ[ℂ]
      ↥(covariantModule hE hl D') :=
    { toFun := fun x =>
        ⟨laurentSectionWrite e (covariantModule hE hl D) x,
          laurent_section_assemble (hE := hE) hl e D D' he x⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        simpa using
          map_add (laurentSectionWrite e (covariantModule hE hl D)) x y
      map_smul' := by
        intro c x
        apply Subtype.ext
        simpa using
          map_smul (laurentSectionWrite e (covariantModule hE hl D)) c x }
  have hLinj : Function.Injective L := by
    intro x y hxy
    apply laurent_section_one_to_one e (covariantModule hE hl D)
    exact congrArg Subtype.val hxy
  have hLsurj : Function.Surjective L := by
    intro z
    obtain ⟨x, hx⟩ :=
      laurent_section_write_all (hE := hE) hl e D D' he z.val z.property
    refine ⟨x, ?_⟩
    apply Subtype.ext
    exact hx
  let E' := LinearEquiv.ofBijective L ⟨hLinj, hLsurj⟩
  refine ⟨E'.symm, ?_⟩
  intro x
  rfl

end BMSZ.Theory.LeviExtension.CompactBase
