import CombUnipotent.LeviExtension.EffectivePunctured
import CombUnipotent.LeviExtension.StableEvaluationOnto
import CombUnipotent.LeviExtension.LaurentGeometricOnto
import CombUnipotent.LeviExtension.LaurentSectionEvaluation
import CombUnipotent.LeviExtension.CovariantEvaluation

/-! # The covariant evaluation composes with Laurent evaluation onto -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit CompactBase
open Analysis.SectionTen.Moment

variable {G V Ω : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Field Ω] [Algebra ℂ Ω]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)
    {N : Type} [AddCommGroup N] [Module ℂ N] [Module (Poly (middle Q E)) N]
    [IsScalarTower ℂ (Poly (middle Q E)) N]
    {H : Subgroup G}

attribute [local instance] coeffModule
open LaurentPolynomial

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The covariant evaluation composes with Laurent evaluation onto. -/
theorem laurent_entry_surjection
    (hcover : ClassicalCover s)
    (hl : H ≤ levi s E)
    (hc : levi s E ⊓ s.realCompact ≤ H)
    (ρ : H →* End ℂ N)
    (hρ : ∀ u, (fun h ↦ ρ h u) ∈ regular (leviRing s H) N)
    (M : Submodule (orbitAlgebra s (grading hE)) (G → laurentValues (Poly (middle Q E)) N))
    (J : ↥M ≃ₗ[ℂ] (ℤ →₀ ↥(covariantModule hE hl (fun h ↦ ρ h⁻¹))))
    (c : Ω) :
    Function.Surjective (((covariantEvaluation hE hl (fun h ↦ ρ h⁻¹)).baseChange Ω).comp (laurentSectionEvaluation (M := ↥M) (F := ↥(covariantModule hE hl (fun h ↦ ρ h⁻¹))) Ω J c)) := by
  have he : Function.Surjective ((covariantEvaluation hE hl (fun h ↦ ρ h⁻¹)).baseChange Ω) :=
    stable_evaluation_onto (hE := hE) (s := s) hcover hl hc ρ hρ
  intro z
  obtain ⟨u, hu⟩ := he z
  obtain ⟨x, hx⟩ := laurent_extended_vector_value (M := ↥M)
    (F := ↥(covariantModule hE hl (fun h ↦ ρ h⁻¹))) Ω J c u
  have hh : laurentSectionEvaluation (M := ↥M)
      (F := ↥(covariantModule hE hl (fun h ↦ ρ h⁻¹))) Ω J c x = u := hx
  refine ⟨x, ?_⟩
  rw [LinearMap.comp_apply, hh]
  exact hu

end BMSZ.Theory.LeviExtension.Effective
