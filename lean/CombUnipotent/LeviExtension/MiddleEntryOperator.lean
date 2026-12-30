import CombUnipotent.LeviExtension.EffectiveUnit

/-! # Multiplication by a linear middle generator on the original complex module -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open Analysis.SectionTen.Moment

variable {W Ω : Type} [AddCommGroup W] [Module ℂ W]
    [Field Ω] [Algebra ℂ Ω] (N : Type) [AddCommGroup N] [Module ℂ N]
    [Module (Poly W) N] [IsScalarTower ℂ (Poly W) N]

/-- Multiplication by a linear middle generator on the original complex module. -/
def middleEntryOperator (b : Coordinate W) : End ℂ N :=
  Algebra.lsmul ℂ ℂ N (MvPolynomial.X b : Poly W)

end BMSZ.Theory.LeviExtension.Effective
