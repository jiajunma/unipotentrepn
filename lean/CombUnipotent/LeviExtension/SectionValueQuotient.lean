import CombUnipotent.LeviExtension.SectionFibreRelations
import CombUnipotent.LeviExtension.MiddleFibreRelations
import CombUnipotent.LeviExtension.WittLeftInverse
import CombUnipotent.LeviExtension.StableResidualQuotient

/-! # Specializing the stable residual quotient theorem gives the middle quotient -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit CompactBase
open Analysis.SectionTen.Moment

variable {G V S Ω : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [CommRing S] [Algebra ℂ S] [Field Ω] [Algebra ℂ Ω]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) {s : Cover G Q}
    {N : Type} [AddCommGroup N] [Module ℂ N] [Module (Poly (middle Q E)) N]
    [IsScalarTower ℂ (Poly (middle Q E)) N]
    {U : Type} [AddCommGroup U] [Module ℂ U] [Module S U] [IsScalarTower ℂ S U]
    {A : Subalgebra ℂ (G → ℂ)}

/-- Specializing the stable residual quotient theorem gives the middle quotient. -/
theorem section_value_quotient
    (u : G → S ⊗[ℂ] End ℂ V)
    (c : S)
    (d : S)
    (F : Submodule A (G → U))
    (h : ∀ b : target u c d, ∀ x ∈ F, b.val • x ∈ F)
    (u₀ : Ω ⊗[ℂ] End ℂ V)
    (c₀ : Ω)
    (y : Ω ⊗[ℂ] End ℂ (middle Q E))
    (e : (Ω ⊗[ℂ] ↥F) →ₗ[Ω] (Ω ⊗[ℂ] N))
    (he : Function.Surjective e)
    (hk : LinearMap.ker e ≤ sectionFibreRelations u c d F h u₀ c₀) :
    letI : Module (target u c d) ↥F := stableFunctionModule _ F h;
    letI : IsScalarTower ℂ (target u c d) ↥F := stable_function_tower _ F h;
    letI : Module (target u c d) (Ω ⊗[ℂ] ↥F) := actionExtensionModule Ω _ ↥F;
    ∀ (hnone : ∀ x : Ω ⊗[ℂ] ↥F, e (totalCoefficient u c d none • x - totalValue u₀ c₀ none • x) = 0)
      (hsome : ∀ (l : Coordinate V) (x : Ω ⊗[ℂ] ↥F), e (totalCoefficient u c d (some l) • x - totalValue u₀ c₀ (some l) • x) = middleEntryValue N y (l.comp (middleLift hE)) (e x)),
      ∃ w : ((Ω ⊗[ℂ] ↥F) ⧸ sectionFibreRelations u c d F h u₀ c₀) ≃ₗ[Ω] ((Ω ⊗[ℂ] N) ⧸ middleFibreRelations N y),
        ∀ x : Ω ⊗[ℂ] ↥F, w ((sectionFibreRelations u c d F h u₀ c₀).mkQ x) = (middleFibreRelations N y).mkQ (e x) := by
  letI : Module (target u c d) ↥F := stableFunctionModule _ F h
  letI : IsScalarTower ℂ (target u c d) ↥F := stable_function_tower _ F h
  letI : Module (target u c d) (Ω ⊗[ℂ] ↥F) := actionExtensionModule Ω _ ↥F
  intro hnone hsome
  have hk' : LinearMap.ker e ≤ totalFibreRelations u c d u₀ c₀ (Ω ⊗[ℂ] ↥F) := by
    simpa only [sectionFibreRelations] using hk
  obtain ⟨w, hw⟩ := stable_residual_quotient u c d u₀ c₀
    (Ω ⊗[ℂ] ↥F) (Ω ⊗[ℂ] N) (Coordinate (middle Q E)) e
    (fun l : Coordinate V ↦ l.comp (middleLift hE))
    (middleEntryValue N y) he (witt_left_inverse hE) hnone hsome hk'
  exact ⟨w, fun x ↦ hw x⟩

end BMSZ.Theory.LeviExtension.Effective
