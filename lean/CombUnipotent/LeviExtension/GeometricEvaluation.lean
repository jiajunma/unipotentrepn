import CombUnipotent.LeviExtension.CovariantFibreEquiv
import CombUnipotent.LeviExtension.PointKernelBaseChange
import CombUnipotent.LeviExtension.PointRangeQuotient

/-! # Evaluation on the split orbit fibre over an arbitrary extension -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open scoped TensorProduct
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective

variable {V G U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [AddCommGroup U] [Module ℂ U]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {s : Cover G Q} {H : Subgroup G}
    (Ω : Type) [Field Ω] [Algebra ℂ Ω]

/-- Evaluation over the extended field has exactly the relations
coming from the entry differences of the actual grading element.
The quotient isomorphism is specified on pure tensors. -/
theorem geometric_evaluation (hs : ClassicalCover s) (hl : H ≤ levi s E)
    (hc : levi s E ⊓ s.realCompact ≤ H)
    (ρ : H →* End ℂ U) (hρ : ∀ u, (fun h ↦ ρ h u) ∈ regular (leviRing s H) U) :
    let F := covariantModule hE hl (fun h ↦ ρ h⁻¹)
    let X : Type := ↥F
    letI : AddCommGroup X := F.addCommGroup
    letI : Module ℂ X := F.module'
    let D (i : V × V) : End ℂ X := Algebra.lsmul ℂ ℂ X (orbitPointEntry s (grading hE) i)
    let K := ⨆ i, LinearMap.range ((D i).baseChange Ω)
    let e : X →ₗ[ℂ] U := covariantEvaluation hE hl (fun h ↦ ρ h⁻¹)
    LinearMap.ker (e.baseChange Ω) = K ∧
      ∃ w : ((Ω ⊗[ℂ] X) ⧸ K) ≃ₗ[Ω] (Ω ⊗[ℂ] U),
        ∀ (c : Ω) (x : F), w (K.mkQ (c ⊗ₜ[ℂ] x)) = c ⊗ₜ[ℂ] x.val 1 := by
  intro F X
  let : AddCommGroup X := F.addCommGroup
  let : Module ℂ X := F.module'
  intro D K e
  have hi (h : H) : Function.Injective (ρ h⁻¹) := by
    have hi' : Function.LeftInverse (ρ h) (ρ h⁻¹) := by
      intro u
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
      rfl
    exact hi'.injective
  have hk := covariant_quotient_ideal hE hs hl hc (fun h ↦ ρ h⁻¹) hi
  rw [levi_point_generators] at hk
  obtain ⟨he, hK⟩ := point_kernel_base_change Ω (orbitPointEntry s (grading hE)) e
    (covariant_surjective hE hs hl hc ρ hρ) hk
  obtain ⟨w, hw⟩ := point_range_quotient (e.baseChange Ω) he K hK
  exact ⟨hK, w, fun c x ↦ (hw _).trans (LinearMap.baseChange_tmul e c x)⟩

end BMSZ.Theory.LeviExtension.CompactBase
