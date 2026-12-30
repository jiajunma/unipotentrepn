import CombUnipotent.LeviExtension.RegularVectorInverse
import CombUnipotent.LeviExtension.VectorTranslateFamily

/-! # Polynomial dependence of the integrand on the ambient variable -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective

variable {V G U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [AddCommGroup U] [Module ℂ U] {Q : ClassicalSpace V}
    {s : Cover G Q} {H : Subgroup G}

/-- The integrand is regular in the ambient group element, with values
in the space of all functions on the subgroup. -/
theorem weighted_family (hs : ClassicalCover s) (ρ : H →* End ℂ U)
    {b : G → U} (hb : b ∈ regular (CoverRing.ring s) U) :
    (fun g (h : H) ↦ ρ h (b (g * h.val))) ∈ regular (CoverRing.ring s) (H → U) := by
  let L : (G → U) →ₗ[ℂ] H → U :=
    LinearMap.pi fun h ↦ (ρ h).comp (LinearMap.proj h.val)
  have hy := regular_vector_inverse hs (vector_translate_family hs 1 hb)
  simp only [one_mul, inv_inv] at hy
  exact regular_post hy L

end BMSZ.Theory.LeviExtension.CompactBase
