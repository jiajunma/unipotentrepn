import CombUnipotent.LeviExtension.TotalCoefficient
import CombUnipotent.LeviExtension.TotalValue
import CombUnipotent.LeviExtension.PointRelations

/-! # Fibre equations for the total symbol on the module -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {G S Ω X : Type} [CommRing S] [Algebra ℂ S] [Field Ω] [Algebra ℂ Ω]
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]

/-- Impose the parameter and the total matrix entries simultaneously. The
grading relations must be proved to follow from these generators. -/
def totalFibreRelations (u : G → S ⊗[ℂ] X) (c d : S) (u₀ : Ω ⊗[ℂ] X) (c₀ : Ω)
    (M : Type) [AddCommGroup M] [Module Ω M] [Module (target u c d) M] :
    Submodule Ω M :=
  pointRelations M (totalCoefficient u c d) (totalValue u₀ c₀)

end BMSZ.Theory.LeviExtension.Effective
