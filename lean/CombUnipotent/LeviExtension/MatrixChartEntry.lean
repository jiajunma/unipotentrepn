import CombUnipotent.LeviExtension.TotalCoefficient

/-! # The parameter and restricted entry functionals on the ambient subspace -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

variable {X ι : Type} [AddCommGroup X] [Module ℂ X] (U : Submodule ℂ X)

/-- The parameter and restricted entry functionals on the ambient subspace. -/
def matrixChartEntry : Option (Dual ℂ X) → Dual ℂ (↥U × ℂ)
  | none => LinearMap.snd ℂ ↥U ℂ
  | some l => l.comp (U.subtype.comp (LinearMap.fst ℂ ↥U ℂ))

end BMSZ.Theory.LeviExtension.Effective
