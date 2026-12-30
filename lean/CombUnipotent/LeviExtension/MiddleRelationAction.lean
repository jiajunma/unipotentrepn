import CombUnipotent.LeviExtension.MiddleRelationValue
import CombUnipotent.LeviExtension.MiddlePointAction
import CombUnipotent.LeviExtension.GeometricReadBaseChange
import CombUnipotent.LeviExtension.MiddleFibreRelations
import CombUnipotent.LeviExtension.RegularOmegaIntertwine
import CombUnipotent.LeviExtension.RegularOperatorInverse
import CombUnipotent.LeviExtension.MiddleTensorFibre

/-! # Base-changed covariance descends to the middle fibre quotient -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective
open Analysis.SectionTen.Moment

variable {G W Ω : Type} [AddCommGroup W] [Module ℂ W] [Field Ω] [Algebra ℂ Ω]
    {A : Subalgebra ℂ (G → ℂ)}
    (N : Type) [AddCommGroup N] [Module ℂ N]
    [Module (Poly W) N] [IsScalarTower ℂ (Poly W) N]


/-- Base-changed covariance descends to the middle fibre quotient. -/
theorem middle_relation_action
    (D : End ℂ N) (R : End ℂ (End ℂ W))
    (hgen : ∀ (b : Coordinate W) (n : N), D ((MvPolynomial.X b : Poly W) • n) = (MvPolynomial.X (b.comp R) : Poly W) • D n)
    (x : Ω ⊗[ℂ] End ℂ W) (b : Coordinate W) (m : Ω ⊗[ℂ] N) :
    (middleFibreRelations N x).mkQ (D.baseChange Ω ((middleEntryOperator N b).baseChange Ω m)) =
      geometricRead Ω b (R.baseChange Ω x) • (middleFibreRelations N x).mkQ (D.baseChange Ω m) := by
  rw [middle_point_action N D R hgen b m,
    middle_relation_value N x (b.comp R) (D.baseChange Ω m),
    geometric_read_base_change R b x]

end BMSZ.Theory.LeviExtension.CompactBase
