import CombUnipotent.LeviExtension.PairedSectionPoint
import CombUnipotent.LeviExtension.WittInverseParameter
import CombUnipotent.LeviExtension.RelationZeroScalar
import CombUnipotent.LeviExtension.RelationTargetPair
import CombUnipotent.LeviExtension.TotalFibreRelations

/-! # The four relation-pair properties hold simultaneously -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S Ω X : Type} [CommRing S] [Algebra ℂ S] [Field Ω] [Algebra ℂ Ω]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (u : G → S ⊗[ℂ] X) (c d : S) (u₀ : Ω ⊗[ℂ] X) (c₀ : Ω)
    (M : Type) [AddCommGroup M] [Module Ω M] [Module (target u c d) M]
    [Module ℂ M] [IsScalarTower ℂ Ω M] [IsScalarTower ℂ (target u c d) M]

/-- The four relation-pair properties hold simultaneously. -/
theorem relation_nonzero (d₀ : Ω) (hc : d * c = 1) (hc₀ : d₀ * c₀ = 1)
    (hP : totalFibreRelations u c d u₀ c₀ M ≠ ⊤) :
    ((fun _ : G ↦ c), c₀) ∈ (relationPairRing (target u c d) (totalFibreRelations u c d u₀ c₀ M)) ∧
      ((fun _ : G ↦ d), d₀) ∈ (relationPairRing (target u c d) (totalFibreRelations u c d u₀ c₀ M)) ∧
      (∀ z : Ω, ((0 : G → S), z) ∈ (relationPairRing (target u c d) (totalFibreRelations u c d u₀ c₀ M)) → z = 0) ∧
      pairedCoordinates (relationPairRing (target u c d) (totalFibreRelations u c d u₀ c₀ M)) u u₀ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := relation_pair_mem (B := target u c d) M
      (totalCoefficient u c d) (totalValue u₀ c₀) none
    simpa [relationPairRing, totalFibreRelations, totalCoefficient, totalValue] using h
  · simpa [relationPairRing] using
      (witt_inverse_parameter u c d u₀ c₀ M d₀ hc hc₀)
  · intro z hz
    refine relation_zero_scalar (target u c d)
      (totalFibreRelations u c d u₀ c₀ M) hP z ?_
    simpa [relationPairRing] using hz
  · exact relation_target_pair u c d u₀ c₀ M

end BMSZ.Theory.LeviExtension.Effective
