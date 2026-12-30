import CombUnipotent.LeviExtension.RegularRestriction

/-! # Restricting a regular function with arbitrary coefficients -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective

variable {V G U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [AddCommGroup U] [Module ℂ U] {Q : ClassicalSpace V}
    {s : Cover G Q} {H : Subgroup G}

/-- Restriction to the subgroup preserves regular functions in
arbitrary vector spaces, including spaces of functions. -/
theorem regular_vector_restriction (H : Subgroup G) {x : G → U}
    (hx : x ∈ regular (CoverRing.ring s) U) :
    (fun h : H ↦ x h.val) ∈ regular (leviRing s H) U := by
  unfold regular at hx
  induction hx using Submodule.span_induction with
  | mem _ hf =>
    obtain ⟨u, rfl⟩ := hf
    exact Submodule.subset_span ⟨u, rfl⟩
  | zero => exact (regular (leviRing s H) U).zero_mem
  | add _ _ _ _ hf hg => exact (regular (leviRing s H) U).add_mem hf hg
  | smul b _ _ hf =>
    exact (regular (leviRing s H) U).smul_mem ⟨_, regular_restriction H b.prop⟩ hf

end BMSZ.Theory.LeviExtension.CompactBase
