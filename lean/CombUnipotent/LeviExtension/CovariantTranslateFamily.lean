import CombUnipotent.LeviExtension.VectorTranslateFamily
import CombUnipotent.LeviExtension.RegularVectorInverse

/-! # The family of positive left translates is regular on the full classical cover -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective

variable {V G U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [AddCommGroup U] [Module ℂ U] {Q : ClassicalSpace V}
    {s : Cover G Q} {H : Subgroup G}

/-- The family of positive left translates is regular on the full classical cover. -/
theorem covariant_translate_family (hs : ClassicalCover s) {x : G → U}
    (hx : x ∈ regular (CoverRing.ring s) U) :
    (fun g k ↦ x (g * k)) ∈ regular (CoverRing.ring s) (G → U) := by
  have h := vector_translate_family hs 1 hx
  have h' := regular_vector_inverse hs h
  simpa only [one_mul, inv_inv] using h'

end BMSZ.Theory.LeviExtension.CompactBase
