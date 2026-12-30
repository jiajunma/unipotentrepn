import CombUnipotent.LeviExtension.RegularScalarInverse

/-! # Inversion on vector-valued functions of the cover -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective

variable {V G U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [AddCommGroup U] [Module ℂ U] {Q : ClassicalSpace V}
    {s : Cover G Q} {H : Subgroup G}

/-- Regularity under inversion extends to the span of constants. -/
theorem regular_vector_inverse (hs : ClassicalCover s) {x : G → U}
    (hx : x ∈ regular (CoverRing.ring s) U) :
    (fun g ↦ x g⁻¹) ∈ regular (CoverRing.ring s) U := by
  unfold regular at hx
  induction hx using Submodule.span_induction with
  | mem _ hf =>
    obtain ⟨u, rfl⟩ := hf
    exact Submodule.subset_span ⟨u, rfl⟩
  | zero => exact (regular (CoverRing.ring s) U).zero_mem
  | add _ _ _ _ hf hg => exact (regular (CoverRing.ring s) U).add_mem hf hg
  | smul b _ _ hf =>
    exact (regular (CoverRing.ring s) U).smul_mem
      ⟨_, regular_scalar_inverse hs b.prop⟩ hf

end BMSZ.Theory.LeviExtension.CompactBase
