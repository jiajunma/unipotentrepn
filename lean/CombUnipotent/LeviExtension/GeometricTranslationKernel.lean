import CombUnipotent.LeviExtension.RegularTranslateIntertwining
import CombUnipotent.LeviExtension.GeometricEvaluation

/-! # At any geometric point of the cover the kernel is the inverse image of the span of the base point entry relations -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open scoped TensorProduct
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective

variable {V G U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [AddCommGroup U] [Module ℂ U]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {s : Cover G Q} {H : Subgroup G}
    {Ω : Type} [Field Ω] [Algebra ℂ Ω]

/-- At any geometric point of the cover the kernel is the inverse image of the span of the base point entry relations. -/
theorem geometric_translation_kernel (hs : ClassicalCover s) (hl : H ≤ levi s E)
    (hc : levi s E ⊓ s.realCompact ≤ H)
    (ρ : H →* End ℂ U) (hρ : ∀ u, (fun h ↦ ρ h u) ∈ regular (leviRing s H) U)
    (χ : CoverRing.ring s →ₐ[ℂ] Ω) :
    let F := covariantModule hE hl (fun h ↦ ρ h⁻¹)
    let X : Type := ↥F
    letI : AddCommGroup X := F.addCommGroup
    letI : Module ℂ X := F.module'
    let D (i : V × V) : End ℂ X := Algebra.lsmul ℂ ℂ X (orbitPointEntry s (grading hE) i)
    let K := ⨆ i, LinearMap.range ((D i).baseChange Ω)
    let T := covariantTranslatePoint hE hs hl (fun h ↦ ρ h⁻¹) χ
    LinearMap.ker (geometricPointEvaluation hE hl (fun h ↦ ρ h⁻¹) χ) = K.comap T := by
  intro F X
  let : AddCommGroup X := F.addCommGroup
  let : Module ℂ X := F.module'
  intro D K T
  rw [← regular_translate_intertwining hE hs hl (fun h ↦ ρ h⁻¹) χ,
    LinearMap.ker_comp, (geometric_evaluation hE Ω hs hl hc ρ hρ).1]

end BMSZ.Theory.LeviExtension.CompactBase
