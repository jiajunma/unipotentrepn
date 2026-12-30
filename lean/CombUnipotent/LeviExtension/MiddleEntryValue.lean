import CombUnipotent.LeviExtension.MiddleEntryOperator

/-! # The difference between a middle action and its geometric point value -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open Analysis.SectionTen.Moment

variable {W Ω : Type} [AddCommGroup W] [Module ℂ W]
    [Field Ω] [Algebra ℂ Ω] (N : Type) [AddCommGroup N] [Module ℂ N]
    [Module (Poly W) N] [IsScalarTower ℂ (Poly W) N]

/-- The difference between a middle action and its geometric point value. -/
def middleEntryValue (y₀ : Ω ⊗[ℂ] End ℂ W) (b : Coordinate W)
    (n : Ω ⊗[ℂ] N) : Ω ⊗[ℂ] N :=
  (middleEntryOperator N b).baseChange Ω n - read b y₀ • n

end BMSZ.Theory.LeviExtension.Effective
