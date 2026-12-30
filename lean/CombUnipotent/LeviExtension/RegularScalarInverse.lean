import CombUnipotent.LeviExtension.LeviRing

/-! # Inversion on the coordinate algebra of the cover -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective

variable {V G U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [AddCommGroup U] [Module ℂ U] {Q : ClassicalSpace V}
    {s : Cover G Q} {H : Subgroup G}

/-- The inverse matrix is given by the bilinear adjoint. In the other
sheet the inverse vacuum is one of the displayed generators. -/
theorem regular_scalar_inverse (hs : ClassicalCover s) {a : G → ℂ}
    (ha : a ∈ CoverRing.ring s) :
    (fun g ↦ a g⁻¹) ∈ CoverRing.ring s := by
  obtain ⟨p, q, hp, hq, he⟩ := split_sheets hs ha
  simp_rw [he]
  exact (CoverRing.ring s).add_mem (matrix_regular hp.inv)
    ((CoverRing.ring s).mul_mem (CoverRing.coord s (.inr false)).prop
      (matrix_regular hq.inv))

end BMSZ.Theory.LeviExtension.CompactBase
