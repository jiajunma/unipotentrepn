import CombUnipotent.LeviExtension.TotalFibreRelations
import CombUnipotent.LeviExtension.RelationPairRing
import CombUnipotent.LeviExtension.RelationPairMem
import CombUnipotent.LeviExtension.PairedCoordinates

/-! # The total entry pairs are compatible on the full module -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S Ω X : Type} [CommRing S] [Algebra ℂ S] [Field Ω] [Algebra ℂ Ω]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (u : G → S ⊗[ℂ] X) (c d : S) (u₀ : Ω ⊗[ℂ] X) (c₀ : Ω)
    (M : Type) [AddCommGroup M] [Module Ω M] [Module (target u c d) M]
    [Module ℂ M] [IsScalarTower ℂ Ω M] [IsScalarTower ℂ (target u c d) M]

/-- The total entry pairs are compatible on the full module. -/
theorem relation_target_pair :
    pairedCoordinates (relationPairRing (target u c d) (totalFibreRelations u c d u₀ c₀ M)) u u₀ := by
  intro l
  change relationPredicate (target u c d)
    (totalFibreRelations u c d u₀ c₀ M)
    ((fun g ↦ read l (u g)), read l u₀)
  simpa [totalFibreRelations, totalCoefficient, totalValue] using
    (relation_pair_mem M (totalCoefficient u c d) (totalValue u₀ c₀) (some l))

end BMSZ.Theory.LeviExtension.Effective
