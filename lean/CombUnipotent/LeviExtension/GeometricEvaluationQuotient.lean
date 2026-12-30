import CombUnipotent.LeviExtension.RegularMapSurjective
import CombUnipotent.LeviExtension.GeometricTranslationKernel
import CombUnipotent.LeviExtension.PointRangeQuotient

/-! # The quotient at the geometric point is the extended coefficient space, with the value prescribed on every pure tensor -/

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

/-- The quotient at the geometric point is the extended coefficient space, with the value prescribed on every pure tensor. -/
theorem geometric_evaluation_quotient (hs : ClassicalCover s) (hl : H ≤ levi s E)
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
    ∃ w : ((Ω ⊗[ℂ] X) ⧸ K.comap T) ≃ₗ[Ω] (Ω ⊗[ℂ] U),
      ∀ (c : Ω) (x : F), w ((K.comap T).mkQ (c ⊗ₜ[ℂ] x)) =
        c • regularPointMap χ U x.val := by
  intro F X
  let : AddCommGroup X := F.addCommGroup
  let : Module ℂ X := F.module'
  intro D K T
  have hker :
      LinearMap.ker (geometricPointEvaluation hE hl (fun h ↦ ρ h⁻¹) χ) =
        K.comap T :=
    geometric_translation_kernel hE hs hl hc ρ hρ χ
  obtain ⟨w, hw⟩ := point_range_quotient
    (geometricPointEvaluation hE hl (fun h ↦ ρ h⁻¹) χ)
    (regular_map_surjective hE hs hl hc ρ hρ χ) (K.comap T) hker
  refine ⟨w, ?_⟩
  intro c x
  rw [hw]
  exact covariant_point_value hE hl (fun h ↦ ρ h⁻¹) χ c x

end BMSZ.Theory.LeviExtension.CompactBase
