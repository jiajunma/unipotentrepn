import CombUnipotent.LeviExtension.StableResidualSurjective
import CombUnipotent.LeviExtension.FibreInducedIsomorphism

/-! # The total-relations quotient is the residual quotient -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S Ω X : Type} [CommRing S] [Algebra ℂ S] [Field Ω] [Algebra ℂ Ω]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]

/-- The total-relations quotient is the residual quotient. -/
theorem stable_residual_quotient
    (u : G → S ⊗[ℂ] X) (c d : S) (u₀ : Ω ⊗[ℂ] X) (c₀ : Ω)
    (M : Type) [AddCommGroup M] [Module Ω M] [Module (target u c d) M]
    (Z : Type) [AddCommGroup Z] [Module Ω Z]
    (J : Type) (e : M →ₗ[Ω] Z) (f : Dual ℂ X → J) (B : J → Z → Z)
    (he : Function.Surjective e) (hf : Function.Surjective f)
    (hnone : ∀ x : M, e (totalCoefficient u c d none • x - totalValue u₀ c₀ none • x) = 0)
    (hsome : ∀ (l : Dual ℂ X) (x : M),
      e (totalCoefficient u c d (some l) • x - totalValue u₀ c₀ (some l) • x) = B (f l) (e x))
    (hk : LinearMap.ker e ≤ totalFibreRelations u c d u₀ c₀ M) :
    ∃ w : (M ⧸ totalFibreRelations u c d u₀ c₀ M) ≃ₗ[Ω]
        (Z ⧸ Submodule.span Ω (Set.range (fun v : J × Z ↦ B v.1 v.2))),
      ∀ x : M, w ((totalFibreRelations u c d u₀ c₀ M).mkQ x) =
        (Submodule.span Ω (Set.range (fun v : J × Z ↦ B v.1 v.2))).mkQ (e x) := by
  exact fibre_induced_isomorphism e he
    (totalFibreRelations u c d u₀ c₀ M)
    (Submodule.span Ω (Set.range (fun v : J × Z ↦ B v.1 v.2))) hk
    (stable_residual_surjective u c d u₀ c₀ M Z J e f B he hf hnone hsome)

end BMSZ.Theory.LeviExtension.Effective
