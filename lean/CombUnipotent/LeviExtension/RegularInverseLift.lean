import CombUnipotent.LeviExtension.RegularScalarInverse

/-! # Lifting a vector-valued function of the inverse subgroup element -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective

variable {V G U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [AddCommGroup U] [Module ℂ U] {Q : ClassicalSpace V}
    {s : Cover G Q} {H : Subgroup G}

/-- Lift the regular function on the subgroup through inversion. The lift
is only required to agree on the subgroup and need not yet be covariant. -/
theorem regular_inverse_lift (hs : ClassicalCover s) {y : H → U}
    (hy : y ∈ regular (leviRing s H) U) :
    ∃ b ∈ regular (CoverRing.ring s) U, ∀ h : H, b h.val = y h⁻¹ := by
  unfold regular at hy
  induction hy using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨u, rfl⟩ := hx
    exact ⟨Function.const G u, Submodule.subset_span ⟨u, rfl⟩, fun _ ↦ rfl⟩
  | zero => exact ⟨0, Submodule.zero_mem _, fun _ ↦ rfl⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨a, ha, he⟩ := hx
    obtain ⟨b, hb, hd⟩ := hy
    exact ⟨_, Submodule.add_mem _ ha hb, fun h ↦ congrArg₂ (· + ·) (he h) (hd h)⟩
  | smul c y _ hy =>
    obtain ⟨a, ha, he⟩ := regular_scalar_lift c.prop
    obtain ⟨b, hb, hd⟩ := hy
    refine ⟨_, (regular (CoverRing.ring s) U).smul_mem
      ⟨_, regular_scalar_inverse hs ha⟩ hb, fun h ↦ ?_⟩
    change a (h⁻¹).val • b h.val = c.val h⁻¹ • y h⁻¹
    rw [he, hd]

end BMSZ.Theory.LeviExtension.CompactBase
