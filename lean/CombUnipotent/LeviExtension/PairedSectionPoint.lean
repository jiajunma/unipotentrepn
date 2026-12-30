import CombUnipotent.LeviExtension.RelationPairMem
import CombUnipotent.LeviExtension.WittInverseParameter
import CombUnipotent.LeviExtension.TotalFibreRelations

/-! # The pair at none belongs to the relation-pair ring -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S Ω X : Type} [CommRing S] [Algebra ℂ S] [Field Ω] [Algebra ℂ Ω]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (u : G → S ⊗[ℂ] X) (c d : S) (u₀ : Ω ⊗[ℂ] X) (c₀ : Ω)
    (M : Type) [AddCommGroup M] [Module Ω M] [Module (target u c d) M]
    [Module ℂ M] [IsScalarTower ℂ Ω M] [IsScalarTower ℂ (target u c d) M]

/-- The pair at none belongs to the relation-pair ring. -/
theorem paired_section_point : ((fun _ : G ↦ c), c₀) ∈ (relationPairRing (target u c d) (totalFibreRelations u c d u₀ c₀ M)) := by
  change relationPredicate (target u c d) (totalFibreRelations u c d u₀ c₀ M) ((fun _ : G ↦ c), c₀)
  simpa [totalFibreRelations, totalCoefficient, totalValue] using relation_pair_mem (B := target u c d) M (totalCoefficient u c d) (totalValue u₀ c₀) (none : Option (Dual ℂ X))

end BMSZ.Theory.LeviExtension.Effective
