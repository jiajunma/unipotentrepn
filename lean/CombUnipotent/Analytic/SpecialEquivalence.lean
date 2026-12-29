import CombUnipotent.Analytic.SpecialRetractionLaws

/-! # Linear coordinates for the traceless and scalar summands -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap LieModule Filter Topology
open scoped Real Matrix.Norms.Operator
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] BMSZ.Counting.Analytic.restrictedComplexLie

/-- Coordinates on the full Lie algebra. The second summand is central. -/
def specialEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    Matrix ι ι ℂ ≃ₗ[ℂ] SpecialLie ι × ℂ where
  toLinearMap := specialSplit
  invFun := specialAssemble
  left_inv := special_assemble_split
  right_inv := special_split_assemble

end BMSZ.Counting.Analytic
